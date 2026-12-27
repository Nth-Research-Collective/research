import Challenge
import RelSquareSC
import FanMap

/-!
# The relator system of a 2-complex with immersed faces

The relators are the faces and the edges that are not in a face.
-/

open List

universe u

namespace PropA

namespace RelSys

variable {V D : Type u} {S : RelSys V D}

/-- A partial isomorphism between relators gives a fold. -/
lemma fold_of_iso (T : S.P → S.P → Prop)
    (h1 : ∀ {p q d p'}, T p q → S.E p d p' → ∃ q', S.E q d q' ∧ T p' q')
    (h2 : ∀ {p q d q'}, T p q → S.E q d q' → ∃ p', S.E p d p' ∧ T p' q')
    (f1 : ∀ {p q q'}, T p q → T p q' → q = q') (f2 : ∀ {p p' q}, T p q → T p' q → p = p')
    {x y : S.P} (h : T x y) : S.Fold x y := by
  have k1 : ∀ {p q m p'}, T p q → S.Run p m p' → ∃ q', S.Run q m q' ∧ T p' q' := by
    intro p q m p' hT hr
    induction hr generalizing q with
    | nil => exact ⟨q, .nil _, hT⟩
    | cons he _ ih =>
      obtain ⟨q1, a, b⟩ := h1 hT he
      obtain ⟨q2, c, d⟩ := ih b
      exact ⟨q2, .cons a c, d⟩
  have k2 : ∀ {p q m q'}, T p q → S.Run q m q' → ∃ p', S.Run p m p' ∧ T p' q' := by
    intro p q m q' hT hr
    induction hr generalizing p with
    | nil => exact ⟨p, .nil _, hT⟩
    | cons he _ ih =>
      obtain ⟨q1, a, b⟩ := h2 hT he
      obtain ⟨q2, c, d⟩ := ih b
      exact ⟨q2, .cons a c, d⟩
  refine fun m => ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨q', a, b⟩ := k1 h hr
    obtain rfl := f1 h b
    exact a
  · obtain ⟨p', a, b⟩ := k2 h hr
    obtain rfl := f2 h b
    exact a

/-- A fold passes along a common path, in both directions. -/
lemma Fold.back {x y x' y' : S.P} {l : List D} (h : S.Fold x' y') (h1 : S.Run x l x')
    (h2 : S.Run y l y') : S.Fold x y := by
  have key : ∀ {x y x' y' : S.P} {l : List D}, S.Fold x' y' → S.Run x l x' → S.Run y l y' →
      ∀ m, S.Run x m x → S.Run y m y := by
    intro x y x' y' l h h1 h2 m hm
    have h3 := (h _).1 (h1.inv.append (hm.append h1))
    obtain ⟨a, h4, h5⟩ := run_append.1 h3
    obtain rfl := h4.func h2.inv
    obtain ⟨b, h6, h7⟩ := run_append.1 h5
    obtain rfl := h7.inj h2
    exact h6
  exact fun m => ⟨key h h1 h2 m, key h.symm h2 h1 m⟩

variable (S) in
/-- A path that starts at `x` is trivial, or it is also read at a position that is not a copy of
`x`. -/
def Pc (x : S.P) (s : List D) : Prop := s = [] ∨ ∃ w, S.Reads w s ∧ ¬ S.Fold x w

lemma Pc.mid {x y : S.P} {u s v : List D} (h : S.Pc x (u ++ (s ++ v))) (hr : S.Run x u y) :
    S.Pc y s := by
  rcases h with h | ⟨w, ⟨w', h1⟩, h2⟩
  · exact Or.inl (append_eq_nil_iff.1 (append_eq_nil_iff.1 h).2).1
  · obtain ⟨a, h3, h4⟩ := run_append.1 h1
    obtain ⟨b, h5, -⟩ := run_append.1 h4
    exact Or.inr ⟨a, ⟨b, h5⟩, fun h => h2 (h.back hr h3)⟩

variable (S) in
/-- A path in a relator that is a product of pieces. -/
inductive Chain : S.P → List (List D) → S.P → Prop
  | nil (x) : Chain x [] x
  | cons {x y z s L} : S.Run x s y → S.Pc x s → Chain y L z → Chain x (s :: L) z

lemma Chain.run {x y : S.P} {L : List (List D)} (h : S.Chain x L y) : S.Run x L.flatten y := by
  induction h with
  | nil => exact .nil _
  | cons h1 _ _ ih => exact h1.append ih

lemma Chain.drop {x z : S.P} {L : List (List D)} (h : S.Chain x L z) : ∀ {u v : List D},
    L.flatten = u ++ v → ∃ y L', L'.length = L.length ∧ S.Run x u y ∧ S.Chain y L' z ∧
      L'.flatten = v := by
  induction h with
  | nil x =>
    intro u v e
    obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.1 e.symm
    exact ⟨x, [], rfl, .nil _, .nil _, rfl⟩
  | @cons x y z s L h1 h2 h3 ih =>
    intro u v e
    rcases append_eq_append_iff.1 (flatten_cons.symm.trans e) with ⟨u', rfl, e'⟩ | ⟨s', rfl, rfl⟩
    · obtain ⟨y', L', a, b, c, d⟩ := ih e'
      exact ⟨y', [] :: L', by simp [a], h1.append b, .cons (.nil _) (Or.inl rfl) c, by simp [d]⟩
    · obtain ⟨y', a, b⟩ := run_append.1 h1
      refine ⟨y', s' :: L, by simp, a, .cons b ?_ h3, by simp⟩
      exact Pc.mid (v := []) (by simpa using h2) a

lemma Chain.take {x z : S.P} {L : List (List D)} (h : S.Chain x L z) : ∀ {u v : List D},
    L.flatten = u ++ v → ∃ y L', L'.length = L.length ∧ S.Chain x L' y ∧ L'.flatten = u := by
  induction h with
  | nil x =>
    intro u v e
    obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.1 e.symm
    exact ⟨x, [], rfl, .nil _, rfl⟩
  | @cons x y z s L h1 h2 h3 ih =>
    intro u v e
    rcases append_eq_append_iff.1 (flatten_cons.symm.trans e) with ⟨u', rfl, e'⟩ | ⟨s', rfl, rfl⟩
    · obtain ⟨y', L', a, b, c⟩ := ih e'
      exact ⟨y', s :: L', by simp [a], .cons h1 h2 b, by simp [c]⟩
    · obtain ⟨y', a, b⟩ := run_append.1 h1
      have hn : ∀ n, S.Chain y' (replicate n []) y' ∧ (replicate n ([] : List D)).flatten = [] := by
        intro n
        induction n with
        | zero => exact ⟨.nil _, rfl⟩
        | succ n ih => exact ⟨.cons (.nil _) (Or.inl rfl) ih.1, by simp [replicate_succ, ih.2]⟩
      refine ⟨y', u :: replicate L.length [], by simp, .cons a ?_ (hn _).1, by simp⟩
      exact Pc.mid (u := []) h2 (.nil _)

/-- The reduction of a product of pieces is a product of the same number of pieces. -/
lemma Chain.red {x z : S.P} {L : List (List D)} (h : S.Chain x L z) :
    ∃ L', L'.length = L.length ∧ S.Chain x L' z ∧ L'.flatten = red S.rev L.flatten := by
  induction h with
  | nil x => exact ⟨[], rfl, .nil _, rfl⟩
  | @cons x y z s L h1 h2 h3 ih =>
    obtain ⟨L', a, b, c⟩ := ih
    obtain ⟨a', t, b', e1, e2, e3⟩ := exists_split (isRed_red (r := S.rev) s)
      (isRed_red (r := S.rev) L.flatten)
    have h4 := h1.red
    rw [e1] at h4
    obtain ⟨p, h5, h6⟩ := run_append.1 h4
    obtain ⟨y', L'', a1, a2, a3, a4⟩ := b.drop (c.trans e2)
    obtain rfl := a2.func h6.inv
    refine ⟨a' :: L'', by simp [a, a1], .cons h5 ?_ a3, ?_⟩
    · have : S.Pc x (PropA.red S.rev s) := by
        rcases h2 with rfl | ⟨w, ⟨w', h7⟩, h8⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w, ⟨w', h7.red⟩, h8⟩
      rw [e1] at this
      exact Pc.mid (u := []) this (.nil _)
    · rw [flatten_cons, flatten_cons, a4, red_append S.rev_rev, e1, e2, red_cancel S.rev_rev,
        red_of_isRed e3]

lemma Chain.filter {x z : S.P} {L : List (List D)} (h : S.Chain x L z) :
    ∃ L', L'.length ≤ L.length ∧ S.Chain x L' z ∧ L'.flatten = L.flatten ∧ ∀ s ∈ L', s ≠ [] := by
  induction h with
  | nil x => exact ⟨[], le_rfl, .nil _, rfl, by simp⟩
  | @cons x y z s L h1 h2 h3 ih =>
    obtain ⟨L', a, b, c, d⟩ := ih
    by_cases hs : s = []
    · subst hs
      obtain rfl := run_nil.1 h1
      exact ⟨L', by simp; omega, b, by simp [c], d⟩
    · exact ⟨s :: L', by simp [a], .cons h1 h2 b, by simp [c], by simpa [hs] using d⟩

lemma Chain.get {x z : S.P} {L : List (List D)} (h : S.Chain x L z) : ∀ i (hi : i < L.length),
    ∃ y, S.Run x (L.take i).flatten y ∧ S.Pc y L[i] := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons h1 h2 h3 ih =>
    rintro (_ | i) hi
    · exact ⟨_, .nil _, h2⟩
    · obtain ⟨y, a, b⟩ := ih i (by simpa using hi)
      exact ⟨y, h1.append a, b⟩

end RelSys

namespace TwoComplex

variable {V : Type u} (X : TwoComplex V)

/-- The edge is a side of a face. -/
def Cov (d : X.Dart) : Prop := ∃ f k, d = X.bd f k ∨ d = X.rev (X.bd f k)

variable {X} in
lemma Cov.rev {d : X.Dart} (h : X.Cov (X.rev d)) : X.Cov d := by
  obtain ⟨f, k, h | h⟩ := h
  · exact ⟨f, k, Or.inr (by rw [← h, X.rev_rev])⟩
  · exact ⟨f, k, Or.inl (by rw [← X.rev_rev d, h, X.rev_rev])⟩

/-- The positions: the vertices of the faces, and the edges that are not in a face. -/
abbrev Pos : Type u := (Σ f, ZMod (X.len f)) ⊕ {d // ¬ X.Cov d}

/-- The reading of an edge. -/
inductive SE : X.Pos → X.Dart → X.Pos → Prop
  | face {f} {k l : ZMod (X.len f)} {d} (h : (d = X.bd f k ∧ l = k + 1) ∨
      (d = X.rev (X.bd f l) ∧ k = l + 1)) : SE (.inl ⟨f, k⟩) d (.inl ⟨f, l⟩)
  | edge {d e} (hd : ¬ X.Cov d) (he : ¬ X.Cov e) (h : e = X.rev d) :
      SE (.inr ⟨d, hd⟩) d (.inr ⟨e, he⟩)

variable {X}

/-- The relator system of a complex with immersed faces. -/
def faceSys (hI : X.Immersed) : RelSys V X.Dart where
  src := X.src
  tgt := X.tgt
  rev := X.rev
  rev_rev := X.rev_rev
  src_rev := X.src_rev
  P := X.Pos
  R := X.Face ⊕ {s : Sym2 X.Dart // ∃ d, ¬ X.Cov d ∧ s(d, X.rev d) = s}
  pt := Sum.elim (fun p => X.src (X.bd p.1 p.2)) fun d => X.src d.1
  rel := Sum.map (fun p => p.1) fun d => ⟨s(d.1, X.rev d.1), d.1, d.2, rfl⟩
  E := X.SE
  E_src h := by
    cases h with
    | face h =>
      rcases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (X.src_rev _).trans (X.closed _ _).symm
    | edge => rfl
  E_rev h := by
    cases h with
    | face h =>
      refine .face ?_
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨X.rev_rev _, h⟩
    | edge hd he h => subst h; exact .edge he hd (X.rev_rev _).symm
  E_fun h h' := by
    cases h with
    | face h =>
      cases h' with
      | face h' =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]
        · subst h2; exact absurd h1 (hI _ _)
        · exact absurd h1.symm (hI _ _)
        · rw [add_right_cancel h2]
    | edge hd he h => cases h' with
      | edge hd he h' => subst h h'; rfl
  E_rel h := by
    cases h with
    | face => rfl
    | edge hd he h =>
      subst h
      refine congrArg Sum.inr (Subtype.ext ?_)
      show s(_, X.rev _) = s(X.rev _, X.rev (X.rev _))
      rw [X.rev_rev, Sym2.eq_swap]
  conn := by
    rintro (⟨f, k⟩ | ⟨d, hd⟩) (⟨g, l⟩ | ⟨e, he⟩) h
    · obtain rfl : f = g := Sum.inl.inj h
      have key : ∀ n : ℕ, ∃ m, RunE X.SE (.inl ⟨f, k⟩) m (.inl ⟨f, k + n⟩) := fun n => by
        induction n with
        | zero => exact ⟨[], by rw [Nat.cast_zero, add_zero]; exact .nil _⟩
        | succ n ih =>
          obtain ⟨m, hm⟩ := ih
          have h2 : ∀ {x y z : X.Pos} {m d}, RunE X.SE x m y → X.SE y d z →
              RunE X.SE x (m ++ [d]) z := by
            intro x y z m d h h'
            induction h with
            | nil => exact .cons h' (.nil _)
            | cons h _ ih => exact .cons h (ih h')
          exact ⟨_, h2 hm (.face (Or.inl ⟨rfl, by push_cast; ring⟩))⟩
      have : NeZero (X.len f) := ⟨(X.len_pos f).ne'⟩
      obtain ⟨m, hm⟩ := key (l - k).val
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hm
      exact ⟨m, hm⟩
    · cases h
    · cases h
    · have h1 : s(d, X.rev d) = s(e, X.rev e) := congrArg Subtype.val (Sum.inr.inj h)
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, -⟩ | ⟨h2, h3⟩
      · exact ⟨[], .nil _⟩
      · exact ⟨[d], .cons (.edge hd he h3.symm) (.nil _)⟩

variable {hI : X.Immersed}

/-- The position after `j` steps of a reading. -/
def pos (c : X.Reading) (j : ℕ) : X.Pos :=
  if c.2.2 then .inl ⟨c.1, c.2.1 + j⟩ else .inl ⟨c.1, c.2.1 + 1 - j⟩

lemma pos_congr (c : X.Reading) {i j : ℕ} (h : (i : ZMod (X.len c.1)) = j) : pos c i = pos c j := by
  unfold pos; rw [h]

lemma pos_iff (c : X.Reading) {i j : ℕ} : pos c i = pos c j ↔ (i : ZMod (X.len c.1)) = j := by
  refine ⟨fun h => ?_, pos_congr c⟩
  unfold pos at h
  split_ifs at h
  · exact add_left_cancel (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)
  · exact sub_right_injective (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)

lemma step (c : X.Reading) (j : ℕ) : X.SE (pos c j) (X.path c j) (pos c (j + 1)) := by
  unfold pos path
  split_ifs
  · exact .face (Or.inl ⟨rfl, by push_cast; ring⟩)
  · have e : c.2.1 + 1 - ((j + 1 : ℕ) : ZMod (X.len c.1)) = c.2.1 - j := by push_cast; ring
    rw [e]
    exact .face (Or.inr ⟨rfl, by ring⟩)

/-- The two edges at a position. -/
lemma step_cases (c : X.Reading) (j : ℕ) {d : X.Dart} {p : X.Pos} (h : X.SE (pos c (j + 1)) d p) :
    (d = X.path c (j + 1) ∧ p = pos c (j + 1 + 1)) ∨ (d = X.rev (X.path c j) ∧ p = pos c j) := by
  have h1 := step c (j + 1)
  have h2 := step c j
  generalize hq : pos c (j + 1) = q at h h2
  obtain ⟨f, k, b⟩ := c
  cases b
  · obtain rfl : Sum.inl ⟨f, k + 1 - ((j + 1 : ℕ) : ZMod (X.len f))⟩ = q := hq
    cases h with
    | face h =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
      · right
        constructor
        · show _ = X.rev (X.rev (X.bd f (k - j)))
          rw [X.rev_rev]; congr 1; push_cast; ring
        · show _ = Sum.inl (⟨f, k + 1 - (j : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f))
          congr 2; push_cast; ring
      · left
        have e := eq_sub_of_add_eq h.symm
        constructor
        · show _ = X.rev (X.bd f (k - ((j + 1 : ℕ) : ZMod (X.len f))))
          rw [e]; congr 2; ring
        · show _ = Sum.inl (⟨f, k + 1 - ((j + 1 + 1 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f))
          rw [e]; congr 2; push_cast; ring
  · obtain rfl : Sum.inl ⟨f, k + ((j + 1 : ℕ) : ZMod (X.len f))⟩ = q := hq
    cases h with
    | face h =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
      · left
        refine ⟨rfl, ?_⟩
        show _ = Sum.inl (⟨f, k + ((j + 1 + 1 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f))
        congr 2; push_cast; ring
      · right
        have e := eq_sub_of_add_eq h.symm
        constructor
        · show _ = X.rev (X.bd f (k + j))
          rw [e]; congr 2; push_cast; ring
        · show _ = Sum.inl (⟨f, k + (j : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f))
          rw [e]; congr 2; push_cast; ring

/-- Each side of a face has a reading that starts with it. -/
lemma start_cases {f} {k : ZMod (X.len f)} {d : X.Dart} {p : X.Pos}
    (h : X.SE (.inl ⟨f, k⟩) d p) :
    ∃ c : X.Reading, c.1 = f ∧ pos c 0 = .inl ⟨f, k⟩ ∧ X.path c 0 = d := by
  cases h with
  | face h =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨f, k, true⟩, rfl, ?_, ?_⟩
      · show Sum.inl (⟨f, k + ((0 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f)) = _
        rw [Nat.cast_zero, add_zero]
      · show X.bd f (k + ((0 : ℕ) : ZMod (X.len f))) = _
        rw [Nat.cast_zero, add_zero]
    · rename_i l
      refine ⟨⟨f, l, false⟩, rfl, ?_, ?_⟩
      · show Sum.inl (⟨f, l + 1 - ((0 : ℕ) : ZMod (X.len f))⟩ : Σ f, ZMod (X.len f)) = _
        rw [Nat.cast_zero, sub_zero]
      · show X.rev (X.bd f (l - ((0 : ℕ) : ZMod (X.len f)))) = _
        rw [Nat.cast_zero, sub_zero]

lemma run_lifts {c : X.Reading} {l : List X.Dart} (o : ℕ)
    (h : ∀ j (h : j < l.length), l[j] = X.path c (o + j)) :
    (faceSys hI).Run (pos c o) l (pos c (o + l.length)) := by
  induction l generalizing o with
  | nil => exact .nil _
  | cons d l ih =>
    have h0 := h 0 (by simp)
    obtain rfl : d = X.path c o := h0
    refine .cons (step c o) ?_
    have := ih (o + 1) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rw [getElem_cons_succ] at this
      rw [this]; congr 1; ring
    rwa [show o + 1 + l.length = o + (l.length + 1) by ring] at this

/-- A reduced path at a face position goes around the face. -/
lemma exists_reading {f} {k : ZMod (X.len f)} {l : List X.Dart} {q : X.Pos}
    (hr : (faceSys hI).Run (.inl ⟨f, k⟩) l q) (h0 : l ≠ []) (hl : IsRed X.rev l) :
    ∃ c : X.Reading, c.1 = f ∧ pos c 0 = .inl ⟨f, k⟩ ∧ X.Lifts c l := by
  rcases l with _ | ⟨d, l⟩
  · exact absurd rfl h0
  obtain ⟨p, h1, h2⟩ := RelSys.run_cons.1 hr
  obtain ⟨c, h3, h4, rfl⟩ := start_cases h1
  refine ⟨c, h3, h4, ?_⟩
  obtain rfl : p = pos c 1 := (faceSys hI).E_fun h1 (by rw [← h4]; exact step c 0)
  have key : ∀ (l : List X.Dart) (j : ℕ), (faceSys hI).Run (pos c (j + 1)) l q →
      IsRed X.rev (X.path c j :: l) → ∀ i (h : i < l.length), l[i] = X.path c (j + 1 + i) := by
    intro l
    induction l with
    | nil => intro j _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | cons e l ih =>
      intro j hr hl
      obtain ⟨p', h5, h6⟩ := RelSys.run_cons.1 hr
      rcases step_cases c j h5 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · rintro (_ | i) hi
        · rfl
        · rw [getElem_cons_succ, ih (j + 1) h6 hl.tail]; congr 1; ring
      · exact absurd rfl (isChain_cons_cons.1 hl).1
  rintro (_ | j) hj
  · rfl
  · rw [getElem_cons_succ, key l 0 h2 hl]; congr 1; ring

/-- Two readings with the same closed path give a fold. -/
lemma fold_of_same {c c' : X.Reading} (o o' : ℕ) (hlen : X.len c.1 = X.len c'.1)
    (h : ∀ j, X.path c (o + j) = X.path c' (o' + j)) :
    (faceSys hI).Fold (pos c o) (pos c' o') := by
  have hz : ∀ i j : ℕ, pos c (o + i) = pos c (o + j) ↔ pos c' (o' + i) = pos c' (o' + j) := by
    intro i j
    rw [pos_iff, pos_iff, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_right_inj,
      add_right_inj, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, hlen]
  -- each step has a predecessor
  have hp : ∀ j, ∃ i, pos c (o + j) = pos c (o + i + 1) ∧ pos c' (o' + j) = pos c' (o' + i + 1) := by
    intro j
    have h1 := X.len_pos c.1
    refine ⟨j + X.len c.1 - 1, ?_, ?_⟩
    · refine pos_congr c ?_
      rw [show o + (j + X.len c.1 - 1) + 1 = o + j + X.len c.1 by omega]; simp
    · refine pos_congr c' ?_
      rw [show o' + (j + X.len c.1 - 1) + 1 = o' + j + X.len c'.1 by omega]; simp
  refine RelSys.fold_of_iso (S := faceSys hI)
    (fun p q => ∃ j, p = pos c (o + j) ∧ q = pos c' (o' + j)) ?_ ?_ ?_ ?_ ⟨0, rfl, rfl⟩
  · rintro _ _ d p' ⟨j, rfl, rfl⟩ he
    obtain ⟨i, h1, h2⟩ := hp j
    rw [h1] at he
    rw [h2]
    rcases step_cases c _ he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨pos c' (o' + i + 1 + 1), ?_, i + 1 + 1, rfl, rfl⟩
      rw [show o + i + 1 = o + (i + 1) by ring, h]; exact step c' _
    · refine ⟨pos c' (o' + i), ?_, i, rfl, rfl⟩
      rw [h]; exact (faceSys hI).E_rev (step c' _)
  · rintro _ _ d p' ⟨j, rfl, rfl⟩ he
    obtain ⟨i, h1, h2⟩ := hp j
    rw [h2] at he
    rw [h1]
    rcases step_cases c' _ he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨pos c (o + i + 1 + 1), ?_, i + 1 + 1, rfl, rfl⟩
      rw [show o' + i + 1 = o' + (i + 1) by ring, ← h]; exact step c _
    · refine ⟨pos c (o + i), ?_, i, rfl, rfl⟩
      rw [← h]; exact (faceSys hI).E_rev (step c _)
  · rintro _ _ _ ⟨j, rfl, rfl⟩ ⟨i, h1, rfl⟩
    exact (hz _ _).1 h1
  · rintro _ _ _ ⟨j, rfl, rfl⟩ ⟨i, rfl, h1⟩
    exact (hz _ _).2 h1

end TwoComplex

end PropA
