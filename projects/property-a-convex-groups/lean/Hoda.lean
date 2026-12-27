import HodaSys
import Cancellation

/-!
# Proposition 4.3

The relator system of a simply connected `C(4)`-`T(4)` complex satisfies the conditions of
`RelSquareSC.lean`.
-/

open List

universe u

namespace PropA

namespace TwoComplex

variable {V : Type u} {X : TwoComplex V}

/-- An edge that is not in a face is read only by its own position. -/
lemma run_edge {hI : X.Immersed} {d : X.Dart} {hd : ¬ X.Cov d} {l : List X.Dart}
    (hl : (faceSys hI).Run (.inr ⟨d, hd⟩) l (.inr ⟨d, hd⟩)) (hr : IsRed X.rev l) : l = [] := by
  rcases l with - | ⟨e, l⟩
  · rfl
  obtain ⟨q, h1, h2⟩ := RelSys.run_cons.1 hl
  cases h1 with
  | edge _ he h =>
    subst h
    rcases l with - | ⟨f, l⟩
    · have := RelSys.run_nil.1 h2
      exact absurd (congrArg Subtype.val (Sum.inr.inj this)) (X.rev_ne d)
    · obtain ⟨q, h1, h2⟩ := RelSys.run_cons.1 h2
      cases h1 with
      | edge _ he h => exact absurd rfl (isChain_cons_cons.1 hr).1

lemma cov_path (c : X.Reading) (j : ℕ) : X.Cov (X.path c j) := by
  unfold path
  split_ifs
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩

lemma flip_path (c : X.Reading) : X.path c.flip 0 = X.rev (X.path c 0) := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · show X.bd f (k + ((0 : ℕ) : ZMod (X.len f))) = X.rev (X.rev (X.bd f (k - ((0 : ℕ) : ZMod (X.len f)))))
    rw [X.rev_rev, Nat.cast_zero, add_zero, sub_zero]
  · show X.rev (X.bd f (k - ((0 : ℕ) : ZMod (X.len f)))) = X.rev (X.bd f (k + ((0 : ℕ) : ZMod (X.len f))))
    rw [Nat.cast_zero, add_zero, sub_zero]

lemma flip_pos (c : X.Reading) : pos c.flip 0 = pos c 1 := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · show Sum.inl (⟨f, k + ((0 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f)) =
      Sum.inl (⟨f, k + 1 - ((1 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f))
    congr 2; push_cast; ring
  · show Sum.inl (⟨f, k + 1 - ((0 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f)) =
      Sum.inl (⟨f, k + ((1 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f))
    congr 2; push_cast; ring

/-- The boundary of a face is not a product of fewer than `p` pieces. -/
lemma HodaC.no_chain {p : ℕ} (h : X.HodaC p) (hp : 1 < p) {c : X.Reading} {q : X.Pos}
    {L : List (List X.Dart)} (hL : L.length < p) (hc : (faceSys h.1).Chain (pos c 0) L q)
    (e : L.flatten = X.boundary c) (hne : ∀ s ∈ L, s ≠ []) : False := by
  let node : ℕ → ℕ := fun i => (L.take i).flatten.length
  have hn : ∀ i (hi : i < L.length), node (i + 1) = node i + L[i].length := fun i hi => by
    show (L.take (i + 1)).flatten.length = _
    rw [take_succ_eq_append_getElem hi, flatten_append, length_append, flatten_singleton]
  have hpre : ∀ i (hi : i < L.length), (L.take i).flatten ++ (L[i] ++ (L.drop (i + 1)).flatten) =
      X.boundary c := fun i hi => by
    rw [← e]
    conv_rhs => rw [← take_append_drop i L, drop_eq_getElem_cons hi, flatten_append, flatten_cons]
  -- the petals
  have key : ∀ i, ∃ w : X.Reading, ∀ hi : i < L.length, X.Lifts w L[i] ∧
      ¬ (faceSys h.1).Fold (pos c (node i)) (pos w 0) := by
    intro i
    by_cases hi : i < L.length
    · obtain ⟨y, h1, h2⟩ := hc.get i hi
      have h3 : y = pos c (node i) := by
        refine h1.func ?_
        have := run_lifts (hI := h.1) (c := c) (l := (L.take i).flatten) 0 fun j hj => by
          have h4 : j < (X.boundary c).length := by rw [← hpre i hi, length_append]; omega
          have h5 := getElem_of_eq (hpre i hi).symm h4
          rw [getElem_append_left hj] at h5
          rw [zero_add, ← boundary_getElem c j h4, h5]
        rwa [zero_add] at this
      subst h3
      have h5 : L[i] ≠ [] := hne _ (getElem_mem hi)
      rcases h2 with h2 | ⟨w, ⟨w', h2⟩, h3⟩
      · exact absurd h2 h5
      have hred : IsRed X.rev L[i] := by
        have hb : IsRed X.rev (X.boundary c) := by
          rw [IsRed, isChain_iff_getElem]
          intro j hj
          rw [boundary_getElem, boundary_getElem]
          intro h6
          unfold path at h6
          split_ifs at h6
          · exact h.1 _ _ (by rw [← h6]; congr 1; push_cast; ring)
          · refine h.1 c.1 (c.2.1 - ((j + 1 : ℕ) : ZMod (X.len c.1))) ?_
            rw [h6, X.rev_rev]; congr 1; push_cast; ring
        rw [← hpre i hi] at hb
        exact (isRed_append.1 (isRed_append.1 hb).2.1).1
      rcases w with ⟨f, k⟩ | ⟨d, hd⟩
      · obtain ⟨w, -, h6, h7⟩ := exists_reading h2 h5 hred
        exact ⟨w, fun _ => ⟨h7, by rw [h6]; exact h3⟩⟩
      · exfalso
        obtain ⟨g, l, hl⟩ := exists_cons_of_ne_nil h5
        have h8 := h2
        rw [hl] at h8
        obtain ⟨_, h8, -⟩ := RelSys.run_cons.1 h8
        have h9 : ∀ g' ∈ L[i], X.Cov g' := fun g' hg => by
          have : g' ∈ X.boundary c := by rw [← hpre i hi]; simp [hg]
          obtain ⟨j, -, rfl⟩ := mem_map.1 this
          exact cov_path c j
        cases h8 with
        | edge => exact hd (h9 _ (by rw [hl]; exact mem_cons_self ..))
    · exact ⟨c, fun h => absurd h hi⟩
  choose w hw using key
  have harc : ∀ i (hi : i < L.length) j, node i + j < node (i + 1) →
      X.path c (node i + j) = X.path (w i) j := by
    intro i hi j hj
    rw [hn i hi] at hj
    have h1 : j < L[i].length := by omega
    have h4 : node i + j < (X.boundary c).length := by
      rw [← hpre i hi, length_append, length_append]; show _ < node i + _; omega
    rw [← (hw i hi).1 j h1, ← boundary_getElem c _ h4]
    simp only [← hpre i hi]
    rw [getElem_append_right (Nat.le_add_right _ _), getElem_append_left (by
      show node i + j - node i < _; omega)]
    congr 1; show node i + j - node i = j; omega
  have hlast : node L.length = X.len c.1 := by
    show (L.take L.length).flatten.length = _
    rw [take_length, e, boundary_length]
  have hlt : ∀ i < L.length, node i < node (i + 1) := fun i hi => by
    rw [hn i hi]
    have := length_pos_iff.2 (hne _ (getElem_mem hi))
    omega
  by_cases hrest : ∀ i < L.length, node (i + 1) - node i < X.len (w i).1
  · obtain ⟨i, hi, h1, h2⟩ := h.2 _ hL
      { centre := c, node := node, node_zero := rfl, node_last := hlast, node_lt := hlt,
        petal := w, arc := harc, rest := hrest }
    exact (hw i hi).2 (fold_of_same (node i) 0 h1 fun j => by rw [zero_add]; exact h2 j)
  · -- the petal is inside the arc: exchange the two faces
    push Not at hrest
    obtain ⟨i, hi, hr⟩ := hrest
    have hle : node (i + 1) ≤ X.len c.1 := by
      have := congrArg length (hpre i hi)
      rw [length_append, length_append, boundary_length] at this
      rw [hn i hi, ← this]; show node i + _ ≤ node i + _; omega
    have h0 := X.len_pos (w i).1
    -- the reading of the central face from the start of the arc
    obtain ⟨c', e1, e2⟩ : ∃ c' : X.Reading, c'.1 = c.1 ∧ ∀ j, X.path c' j = X.path c (node i + j) := by
      obtain ⟨f, k, b⟩ := c
      cases b
      · refine ⟨⟨f, k - (node i : ZMod (X.len f)), false⟩, rfl, fun j => ?_⟩
        show X.rev (X.bd f (k - (node i : ZMod (X.len f)) - (j : ZMod (X.len f)))) =
          X.rev (X.bd f (k - ((node i + j : ℕ) : ZMod (X.len f))))
        congr 2; push_cast; ring
      · refine ⟨⟨f, k + (node i : ZMod (X.len f)), true⟩, rfl, fun j => ?_⟩
        show X.bd f (k + (node i : ZMod (X.len f)) + (j : ZMod (X.len f))) =
          X.bd f (k + ((node i + j : ℕ) : ZMod (X.len f)))
        congr 1; push_cast; ring
    have hle2 : X.len (w i).1 ≤ X.len c.1 := by omega
    rcases hle2.lt_or_eq with hlt2 | heq
    · obtain ⟨a, ha, h1, -⟩ := h.2 1 hp
        { centre := w i, node := fun a => if a = 0 then 0 else X.len (w i).1
          node_zero := rfl, node_last := rfl
          node_lt := fun a ha => by
            obtain rfl : a = 0 := by omega
            exact h0
          petal := fun _ => c'
          arc := fun a ha j hj => by
            obtain rfl : a = 0 := by omega
            have hj : 0 + j < X.len (w i).1 := hj
            show X.path (w i) (0 + j) = _
            rw [e2, zero_add, harc i hi j (by omega)]
          rest := fun a ha => by
            obtain rfl : a = 0 := by omega
            show X.len (w i).1 - 0 < _
            rw [e1]; omega }
      have h1 : X.len (w i).1 = X.len c'.1 := h1
      rw [e1] at h1
      omega
    · refine (hw i hi).2 (fold_of_same (node i) 0 heq.symm fun j => ?_)
      rw [zero_add]
      have hm : 0 < X.len c.1 := X.len_pos _
      have k1 : X.path c (node i + j) = X.path c (node i + j % X.len c.1) :=
        path_congr c (by push_cast; rw [ZMod.natCast_mod])
      have k2 : X.path (w i) j = X.path (w i) (j % X.len (w i).1) :=
        path_congr _ (by rw [ZMod.natCast_mod])
      rw [k1, k2, heq]
      have := Nat.mod_lt j hm
      exact harc i hi _ (by omega)

/-- A closed path in a relator that is a product of fewer than `p` pieces is freely trivial. -/
lemma HodaC.red_eq_nil {p : ℕ} (h : X.HodaC p) (hp : 1 < p) {x : X.Pos} {L : List (List X.Dart)}
    (hL : L.length < p) (hc : (faceSys h.1).Chain x L x) : red X.rev L.flatten = [] := by
  obtain ⟨L1, a1, b1, c1⟩ := hc.red
  by_contra hne
  have hr := b1.run
  rw [c1] at hr
  rcases x with ⟨f, k⟩ | ⟨d, hd⟩
  · obtain ⟨c, rfl, h2, h3⟩ := exists_reading hr hne (isRed_red _)
    have h4 := run_lifts (hI := h.1) (c := c) 0 fun j hj => by rw [zero_add]; exact h3 j hj
    rw [h2] at h4
    have h5 : pos c (0 + (red X.rev L.flatten).length) = pos c 0 := (hr.func h4).symm.trans h2.symm
    rw [pos_iff, zero_add, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at h5
    have h6 := Nat.le_of_dvd (length_pos_iff.2 hne) h5
    -- the path starts with the boundary of the face
    have h7 : L1.flatten = X.boundary c ++ (red X.rev L.flatten).drop (X.len c.1) := by
      rw [c1]
      conv_lhs => rw [← take_append_drop (X.len c.1) (red (faceSys h.1).rev L.flatten)]
      congr 1
      refine ext_getElem ?_ fun j h8 h9 => ?_
      · rw [boundary_length, length_take]; exact min_eq_left h6
      · rw [getElem_take, boundary_getElem]; exact h3 j _
    obtain ⟨y, L2, a2, b2, c2⟩ := b1.take h7
    obtain ⟨L3, a3, b3, c3, d3⟩ := b2.filter
    rw [← h2] at b3
    exact h.no_chain hp (by omega) b3 (c3.trans c2) d3
  · exact hne (run_edge hr (isRed_red _))

/-- A path that is read at a second position is a piece, or the positions are copies. -/
lemma pc_or {hI : X.Immersed} {x z : X.Pos} {a : List X.Dart} (r : (faceSys hI).Reads z a) :
    (faceSys hI).Pc x a ∨ (faceSys hI).Fold x z := by
  by_cases h : (faceSys hI).Fold x z
  · exact Or.inr h
  · exact Or.inl (Or.inr ⟨z, r, h⟩)

lemma HodaC.three (h : X.HodaC 4) {x₀ x₁ x₂ z₀ z₁ z₂ : X.Pos} {a b c : List X.Dart}
    (h0 : (faceSys h.1).Run x₀ a x₁) (h1 : (faceSys h.1).Run x₁ b x₂)
    (h2 : (faceSys h.1).Run x₂ c x₀) (r0 : (faceSys h.1).Reads z₀ a)
    (r1 : (faceSys h.1).Reads z₁ b) (r2 : (faceSys h.1).Reads z₂ c) :
    red X.rev (a ++ (b ++ c)) = [] ∨ (faceSys h.1).Fold x₀ z₀ ∨ (faceSys h.1).Fold x₁ z₁ ∨
      (faceSys h.1).Fold x₂ z₂ := by
  rcases pc_or (x := x₀) r0 with p0 | f0
  · rcases pc_or (x := x₁) r1 with p1 | f1
    · rcases pc_or (x := x₂) r2 with p2 | f2
      · left
        have := h.red_eq_nil (by norm_num) (L := [a, b, c]) (by simp)
          (.cons h0 p0 (.cons h1 p1 (.cons h2 p2 (.nil _))))
        simpa using this
      · exact Or.inr (Or.inr (Or.inr f2))
    · exact Or.inr (Or.inr (Or.inl f1))
  · exact Or.inr (Or.inl f0)

/-- A position that reads two edges is a corner of a face. -/
lemma exists_corner {hI : X.Immersed} {x : X.Pos} {g g' : X.Dart} (hne : g ≠ g')
    (h : (faceSys hI).Reads x [g]) (h' : (faceSys hI).Reads x [g']) :
    ∃ c : X.Reading, X.path c 0 = X.rev g ∧ X.path c 1 = g' ∧ pos c 1 = x := by
  obtain ⟨y, h⟩ := h
  obtain ⟨y', h'⟩ := h'
  have h := RelSys.run_single.1 h
  have h' := RelSys.run_single.1 h'
  rcases x with ⟨f, k⟩ | ⟨d, hd⟩
  · rcases y with ⟨f', l⟩ | y
    · obtain rfl : f = f' := by cases h; rfl
      obtain ⟨c, -, h1, h2⟩ := start_cases ((faceSys hI).E_rev h)
      have h3 : pos c 1 = .inl ⟨f, k⟩ := by
        have := step c 0
        rw [h1, h2] at this
        exact (faceSys hI).E_fun this ((faceSys hI).E_rev h)
      refine ⟨c, h2, ?_, h3⟩
      rw [← h3] at h'
      rcases step_cases c 0 h' with ⟨h4, -⟩ | ⟨h4, -⟩
      · exact h4.symm
      · rw [h2] at h4
        exact absurd (h4.trans (X.rev_rev g)).symm hne
    · cases h
  · cases h with
    | edge => cases h' with
      | edge => exact absurd rfl hne

theorem c4t4 (h : X.HodaC 4) (ht : X.HodaT 4) : (faceSys h.1).C4T4 where
  three h0 h1 h2 _ _ _ r0 r1 r2 := h.three h0 h1 h2 r0 r1 r2
  vertex := by
    -- a corner of a face with one or two sides
    have small : ∀ {x y z : X.Pos} {g g' : X.Dart}, g ≠ g' → (faceSys h.1).Reads y [g] →
        (faceSys h.1).Reads z [g'] → ∀ c : X.Reading, X.path c 0 = X.rev g → X.path c 1 = g' →
        pos c 1 = x → X.len c.1 ≤ 2 → (faceSys h.1).Fold x y ∨ (faceSys h.1).Fold x z := by
      intro x y z g g' hne hy hz c h0 h1 hx hl
      have hpos := X.len_pos c.1
      have s0 : (faceSys h.1).E (pos c 0) (X.rev g) x := by rw [← h0, ← hx]; exact step c 0
      have s1 : (faceSys h.1).E x g' (pos c 2) := by rw [← h1, ← hx]; exact step c 1
      by_cases h2 : X.len c.1 = 1
      · have e1 : pos c 2 = x := by
          rw [← hx]; exact pos_congr c (by rw [ZMod.natCast_eq_natCast_iff, h2]; decide)
        rw [e1] at s1
        rcases h.three (a := [g']) (b := []) (c := []) (RelSys.run_single.2 s1) (.nil _) (.nil _)
          hz ⟨y, .nil y⟩ ⟨y, .nil y⟩ with h3 | h3 | h3 | h3
        · rw [append_nil, append_nil, red_of_isRed (isChain_singleton _)] at h3
          exact absurd h3 (by simp)
        · exact Or.inr h3
        · exact Or.inl h3
        · exact Or.inl h3
      · have h2 : X.len c.1 = 2 := by omega
        have e1 : pos c 2 = pos c 0 :=
          pos_congr c (by rw [ZMod.natCast_eq_natCast_iff, h2]; decide)
        rw [e1] at s1
        obtain ⟨y', hy⟩ := hy
        have hy := RelSys.run_single.1 hy
        rcases h.three (a := [g']) (b := [X.rev g]) (c := []) (RelSys.run_single.2 s1)
          (RelSys.run_single.2 s0) (.nil _) hz
          ⟨y, RelSys.run_single.2 ((faceSys h.1).E_rev hy)⟩ ⟨y, .nil y⟩ with h3 | h3 | h3 | h3
        · have h4 := eq_inv_of_red_eq_nil (r := X.rev) X.rev_rev (isChain_singleton g')
            (isChain_singleton (X.rev g)) (by simpa using h3)
          have h5 : X.rev g = X.rev g' := by simpa [PropA.inv] using h4
          exact absurd (by rw [← X.rev_rev g, h5, X.rev_rev]) hne
        · exact Or.inr h3
        · refine Or.inl (h3.back (l := [g]) ?_ (RelSys.run_single.2 hy))
          have h4 : (faceSys h.1).E x (X.rev (X.rev g)) (pos c 0) := (faceSys h.1).E_rev s0
          rw [X.rev_rev] at h4
          exact RelSys.run_single.2 h4
        · exact Or.inl h3
    intro x₀ x₁ x₂ g₀ g₁ g₂ n01 n12 n20 m01 m12 m20 a0 a1 b1 b2 c2 c0
    obtain ⟨c₁, d1, e1, f1⟩ := exists_corner m01 a1 b1
    obtain ⟨c₂, d2, e2, f2⟩ := exists_corner m12 b2 c2
    obtain ⟨c₀, d0, e0, f0⟩ := exists_corner m20 c0 a0
    by_cases l1 : X.len c₁.1 ≤ 2
    · rcases small m01 a0 b2 c₁ d1 e1 f1 l1 with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h1)
    by_cases l2 : X.len c₂.1 ≤ 2
    · rcases small m12 b1 c0 c₂ d2 e2 f2 l2 with h1 | h1
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr h1)
    by_cases l0 : X.len c₀.1 ≤ 2
    · rcases small m20 c2 a1 c₀ d0 e0 f0 l0 with h1 | h1
      · exact Or.inr (Or.inr h1.symm)
      · exact Or.inl h1
    -- the three petals
    obtain ⟨i, h1, h2⟩ := ht.2 3 le_rfl (by norm_num)
      { spoke := ![g₀, g₁, g₂]
        petal := ![c₁, c₂, c₀]
        enter := fun i => by fin_cases i; exacts [d1, d2, d0]
        leave := fun i => by fin_cases i; exacts [e1, e2, e0]
        rest := fun i => by fin_cases i; exacts [not_le.1 l1, not_le.1 l2, not_le.1 l0] }
    have key : ∀ {c c' : X.Reading}, X.len c.1 = X.len c'.1 →
        (∀ j, X.path c (1 + j) = X.path c'.flip j) → (faceSys h.1).Fold (pos c 1) (pos c' 1) := by
      intro c c' h1 h2
      rw [← flip_pos c']
      exact fold_of_same (c' := c'.flip) 1 0 h1 fun j => by rw [zero_add]; exact h2 j
    fin_cases i
    · have := key (c := c₁) (c' := c₂) h1 h2
      rw [f1, f2] at this
      exact Or.inr (Or.inl this)
    · have := key (c := c₂) (c' := c₀) h1 h2
      rw [f2, f0] at this
      exact Or.inr (Or.inr this)
    · have := key (c := c₀) (c' := c₁) h1 h2
      rw [f0, f1] at this
      exact Or.inl this

lemma isPath_iff {hI : X.Immersed} {v w : V} {l : List X.Dart} :
    X.IsPath v l w ↔ (faceSys hI).Path v l w := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons _ ih => exact RelSys.Path.cons (S := faceSys hI) ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons _ ih => exact IsPath.cons (X := X) ih

lemma hom_of_homotopic {hI : X.Immersed} {v : V} {l l' : List X.Dart} (h : X.Homotopic v l l') :
    (faceSys hI).Hom v l l' := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons _ ih => exact RelSys.Hom.cons (S := faceSys hI) ih
  | backtrack d l => exact RelSys.Hom.back (S := faceSys hI) d l
  | face c l =>
    have h1 := run_lifts (hI := hI) (c := c) (l := X.boundary c) 0 fun j hj => by
      rw [boundary_getElem, zero_add]
    rw [boundary_length, zero_add, pos_congr c (i := X.len c.1) (j := 0) (by simp)] at h1
    have := RelSys.Hom.loop l h1
    rwa [← (faceSys hI).E_src (step c 0)] at this

theorem good (hI : X.Immersed) (hX : X.IsSimplyConnected) (hv : ∀ v, ∃ w, X.graph.Adj v w) :
    (faceSys hI).Good := by
  have hedge : ∀ d, ∃ x y, (faceSys hI).E x d y := fun d => by
    by_cases hd : X.Cov d
    · obtain ⟨f, k, rfl | rfl⟩ := hd
      · exact ⟨.inl ⟨f, k⟩, .inl ⟨f, k + 1⟩, .face (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨.inl ⟨f, k + 1⟩, .inl ⟨f, k⟩, .face (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨_, _, .edge hd (fun h => hd h.rev) rfl⟩
  refine ⟨hedge, fun v => ?_, ?_, fun v w => ?_, fun v l h => hom_of_homotopic
    (hX.2 v l (isPath_iff.2 h))⟩
  · obtain ⟨w, -, d, rfl, -⟩ := hv v
    obtain ⟨x, y, h⟩ := hedge d
    exact ⟨x, ((faceSys hI).E_src h).symm⟩
  · rintro (f | ⟨s, d, hd, rfl⟩)
    · exact ⟨.inl ⟨f, (0 : ZMod (X.len f))⟩, rfl⟩
    · exact ⟨.inr ⟨d, hd⟩, rfl⟩
  · obtain ⟨p⟩ := hX.1.preconnected v w
    induction p with
    | nil => exact ⟨[], .nil _⟩
    | cons h _ ih =>
      obtain ⟨-, d, rfl, rfl⟩ := h
      obtain ⟨l, hl⟩ := ih
      exact ⟨d :: l, .cons hl⟩

lemma bounded (hI : X.Immersed) {N : ℕ} (h1 : ∀ v, {d | X.src d = v}.encard ≤ N)
    (h2 : ∀ v, {f | ∃ k, X.src (X.bd f k) = v}.encard ≤ N) (h3 : ∀ f, X.len f ≤ N) :
    (faceSys hI).Bounded (N * N + N + 2) := by
  classical
  have hv : ∀ f (k : ZMod (X.len f)), k.val < N := fun f k => by
    have : NeZero (X.len f) := ⟨(X.len_pos f).ne'⟩
    exact k.val_lt.trans_le (h3 f)
  have hinj : ∀ f, Function.Injective (ZMod.val : ZMod (X.len f) → ℕ) := fun f => by
    have : NeZero (X.len f) := ⟨(X.len_pos f).ne'⟩
    exact ZMod.val_injective _
  have hN : {k : ℕ | k < N}.encard = N := by
    rw [show {k : ℕ | k < N} = ((Finset.range N : Finset ℕ) : Set ℕ) by ext; simp,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  refine ⟨fun v => ?_, ?_⟩
  · have : {x | (faceSys hI).pt x = v} ⊆
        Sum.inl '' {p : Σ f, ZMod (X.len f) | X.src (X.bd p.1 p.2) = v} ∪
        Sum.inr '' {d : {d // ¬ X.Cov d} | X.src d.1 = v} := by
      rintro (p | d) h
      · exact Or.inl ⟨p, h, rfl⟩
      · exact Or.inr ⟨d, h, rfl⟩
    refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
    have c1 : {p : Σ f, ZMod (X.len f) | X.src (X.bd p.1 p.2) = v}.encard ≤ (N * N : ℕ) := by
      refine (Set.encard_le_encard_of_injOn (f := fun p => (p.1, p.2.val))
        (t := {f | ∃ k, X.src (X.bd f k) = v} ×ˢ {k : ℕ | k < N}) ?_ ?_).trans ?_
      · rintro ⟨f, k⟩ h; exact ⟨⟨k, h⟩, hv f k⟩
      · rintro ⟨f, k⟩ - ⟨g, l⟩ - h
        obtain rfl : f = g := congrArg Prod.fst h
        exact congrArg (Sigma.mk f) (hinj f (congrArg Prod.snd h))
      · rw [Set.encard_prod, hN, Nat.cast_mul]
        exact mul_le_mul' (h2 v) le_rfl
    have c2 : {d : {d // ¬ X.Cov d} | X.src d.1 = v}.encard ≤ N := by
      refine le_trans ?_ (h1 v)
      exact Set.encard_le_encard_of_injOn (f := Subtype.val) (fun d hd => hd)
        Subtype.val_injective.injOn
    have d1 := (Set.encard_image_le (Sum.inl : _ → X.Pos) _).trans c1
    have d2 := (Set.encard_image_le (Sum.inr : _ → X.Pos) _).trans c2
    refine (add_le_add d1 d2).trans ?_
    norm_cast; omega
  · rintro (f | ⟨s, d, hd, rfl⟩)
    · refine (Set.encard_le_encard_of_injOn (t := {k : ℕ | k < N})
        (f := Sum.elim (fun p => p.2.val) fun _ => 0) ?_ ?_).trans ?_
      · rintro (⟨g, k⟩ | d) h
        · exact hv g k
        · cases h
      · rintro (⟨g, k⟩ | d) h (⟨g', k'⟩ | d') h' e
        · obtain rfl : g = f := Sum.inl.inj h
          obtain rfl : g' = g := Sum.inl.inj h'
          exact congrArg Sum.inl (congrArg (Sigma.mk g') (hinj g' e))
        · cases h'
        · cases h
        · cases h
      · rw [hN]; norm_cast; nlinarith
    · have : {x | (faceSys hI).rel x = .inr ⟨s(d, X.rev d), d, hd, rfl⟩} ⊆
          {.inr ⟨d, hd⟩, .inr ⟨X.rev d, fun h => hd h.rev⟩} := by
        rintro (p | ⟨e, he⟩) h
        · cases h
        · have h4 : s(e, X.rev e) = s(d, X.rev d) := congrArg Subtype.val (Sum.inr.inj h)
          rcases Sym2.eq_iff.1 h4 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      refine (Set.encard_le_encard this).trans ((Set.encard_insert_le _ _).trans ?_)
      refine (add_le_add_left (Set.encard_singleton _).le 1).trans ?_
      norm_cast; omega

end TwoComplex

theorem proposition_4_3 : Proposition_4_3.{u} := by
  rintro V Y hY hC hT ⟨N, h1, h2, h3⟩
  rcases subsingleton_or hY.1 with h0 | hv
  · exact cancellation_of_subsingleton hY.1
  have hD : BoundedDegree Y.graph := ⟨N, fun v => by
    refine le_trans ?_ ((Set.encard_image_le Y.tgt _).trans (h1 v))
    refine Set.encard_le_encard ?_
    rintro w ⟨-, d, h, h'⟩
    exact ⟨d, h, h'⟩⟩
  exact RelSys.conclusion (TwoComplex.c4t4 hC hT) (TwoComplex.good hC.1 hY hv)
    (TwoComplex.bounded hC.1 h1 h2 h3) hY.1 hD fun _ _ => Iff.rfl

end PropA
