import FamilySys

/-!
# The condition `C(p)` for relator systems of families

A closed path in a relator that is a product of fewer than `p` pieces is freely trivial.
-/

open List

universe u

namespace PropA

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} {F : RelatorFamily Θ}
variable {C : ∀ i, Set (F.R i)} {hC : F.Conn C}

/-- All edges of the path are in the relator `j`. -/
def Inside (F : RelatorFamily Θ) (j : F.ι) (s : List Θ.Dart) : Prop :=
  ∀ d ∈ s, ∃ e : (F.graph j).Dart, (F.map j).mapDart e = d

lemma mapDart_inj {j : F.ι} : Function.Injective (F.map j).mapDart := fun d e h => by
  have h1 : F.map j d.fst = F.map j e.fst := congrArg (fun d => d.fst) h
  have h2 : F.map j d.snd = F.map j e.snd := congrArg (fun d => d.snd) h
  exact SimpleGraph.Dart.ext _ _ (Prod.ext (map_inj h1) (map_inj h2))

/-- A path in a relator lifts to it. -/
lemma Inside.lift {j : F.ι} {s : List Θ.Dart} (h : F.Inside j s)
    (hs : s.IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm) :
    ∃ a : F.Lift s, a.1.1 = j := by
  have : ∃ l : List (F.graph j).Dart, l.map (F.map j).mapDart = s := by
    induction s with
    | nil => exact ⟨[], rfl⟩
    | cons d s ih =>
      obtain ⟨l, hl⟩ := ih (fun d hd => h d (mem_cons_of_mem _ hd)) hs.tail
      obtain ⟨e, he⟩ := h d (mem_cons_self ..)
      exact ⟨e :: l, by rw [map_cons, he, hl]⟩
  obtain ⟨l, rfl⟩ := this
  refine ⟨⟨⟨j, l⟩, ?_, rfl⟩, rfl⟩
  rw [isChain_map] at hs
  exact hs.imp fun a b hab => map_inj hab.1

/-- A nontrivial immersed path in two relators is a piece. -/
lemma isPiece {i j : F.ι} (hij : i ≠ j) {s : List Θ.Dart} (h0 : s ≠ [])
    (hs : s.IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm) (h1 : F.Inside i s)
    (h2 : F.Inside j s) : F.IsPiece s := by
  obtain ⟨a, ha⟩ := h1.lift hs
  obtain ⟨b, hb⟩ := h2.lift hs
  refine ⟨h0, hs, a, b, ?_⟩
  rintro rfl
  exact hij (ha.symm.trans hb)

lemma chain_of_run {p q : (sys C hC).P} {l : List Θ.Dart} (h : (sys C hC).Run p l q)
    (hr : IsRed (sys C hC).rev l) : l.IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm := by
  induction h with
  | nil => exact .nil
  | cons hd h ih =>
    refine isChain_cons.2 ⟨fun e he => ⟨?_, (isChain_cons.1 hr).1 e he⟩, ih hr.tail⟩
    cases h with
    | nil => cases he
    | cons h1 h =>
      obtain rfl := Option.some.inj he
      exact (RelSys.E_tgt hd).trans ((sys C hC).E_src h1).symm

lemma inside_of_run {i : F.ι} {x : C i} {q : (sys C hC).P} {l : List Θ.Dart}
    (h : (sys C hC).Run (.inl ⟨i, x⟩) l q) :
    F.Inside i l ∧ ∃ y, q = .inl ⟨i, y⟩ := by
  generalize hp : (Sum.inl ⟨i, x⟩ : F.Pos C) = p at h
  induction h generalizing x with
  | nil => subst hp; exact ⟨by rintro d ⟨⟩, x, rfl⟩
  | @cons p p' q d l hd h ih =>
    subst hp
    cases hd with
    | @rel _ x y hx hy h1 _ hd' =>
      obtain ⟨h2, h3⟩ := ih (x := ⟨y, hy⟩) rfl
      refine ⟨fun e he => ?_, h3⟩
      rcases mem_cons.1 he with rfl | he
      · exact ⟨_, hd'.symm⟩
      · exact h2 e he

/-- `P` is a set of boundary paths that contains an initial part of each cyclically reduced closed
path in a relator, and no path in `P` is a product of fewer than `p` pieces. -/
structure Short (F : RelatorFamily Θ) (C : ∀ i, Set (F.R i)) (hC : F.Conn C) (p : ℕ)
    (P : List Θ.Dart → Prop) : Prop where
  start : ∀ {i x d l}, (sys C hC).Run (.inl ⟨i, x⟩) (d :: l) (.inl ⟨i, x⟩) →
    IsRed (sys C hC).rev ((d :: l) ++ [d]) → ∃ l' m, d :: l = l' ++ m ∧ l' ≠ [] ∧ P l'
  short : ∀ l, P l → ¬ ∃ L : List (List Θ.Dart), L.length < p ∧ (∀ s ∈ L, F.IsPiece s) ∧
    L.flatten = l

lemma exists_sublists {α : Type*} {L : List (List α)} {l : List α} (h : l <+ L.flatten) :
    ∃ L' : List (List α), L'.length = L.length ∧ L'.flatten = l ∧
      ∀ s ∈ L', ∃ t ∈ L, s <+ t := by
  induction L generalizing l with
  | nil => exact ⟨[], rfl, (sublist_nil.1 h).symm, by simp⟩
  | cons t L ih =>
    obtain ⟨l1, l2, rfl, h1, h2⟩ := sublist_append_iff.1 h
    obtain ⟨L', e1, e2, e3⟩ := ih h2
    refine ⟨l1 :: L', by simp [e1], by simp [e2], ?_⟩
    rintro s hs
    rcases mem_cons.1 hs with rfl | hs
    · exact ⟨t, mem_cons_self .., h1⟩
    · obtain ⟨t', h3, h4⟩ := e3 s hs
      exact ⟨t', mem_cons_of_mem _ h3, h4⟩

/-- A reduced closed path in the relator `i` that is a part of a product of fewer than `p` paths,
each in another relator, is trivial. -/
lemma Short.eq_nil {p : ℕ} {P : List Θ.Dart → Prop} (h : F.Short C hC p P) {i : F.ι}
    {L : List (List Θ.Dart)} (hL : L.length < p) (hg : ∀ s ∈ L, s = [] ∨ ∃ j ≠ i, F.Inside j s)
    (n : ℕ) : ∀ {x : C i} {l : List Θ.Dart}, l.length ≤ n → l <+ L.flatten →
      (sys C hC).Run (.inl ⟨i, x⟩) l (.inl ⟨i, x⟩) → IsRed (sys C hC).rev l → l = [] := by
  induction n with
  | zero => intro x l hl; exact fun _ _ _ => length_eq_zero_iff.1 (Nat.le_zero.1 hl)
  | succ n ih =>
    intro x l hl hs hr hred
    rcases l with - | ⟨d, l⟩
    · rfl
    exfalso
    by_cases hc : IsRed (sys C hC).rev ((d :: l) ++ [d])
    · -- the path is cyclically reduced
      obtain ⟨l', m, e, h1, h2⟩ := h.start hr hc
      rw [e] at hs hr hred
      obtain ⟨y, hr1, -⟩ := RelSys.run_append.1 hr
      have hch := chain_of_run hr1 (isRed_append.1 hred).1
      obtain ⟨L', e1, e2, e3⟩ := exists_sublists ((sublist_append_left _ _).trans hs)
      refine h.short l' h2 ⟨L'.filter (· ≠ []), (length_filter_le _ _).trans_lt (by omega), ?_, ?_⟩
      · intro s hs'
        obtain ⟨hs1, hs2⟩ := mem_filter.1 hs'
        have hs2 : s ≠ [] := by simpa using hs2
        obtain ⟨t, ht, hst⟩ := e3 s hs1
        rcases hg t ht with rfl | ⟨j, hj, h3⟩
        · exact absurd (sublist_nil.1 hst) hs2
        obtain ⟨A, B, hAB⟩ := append_of_mem hs1
        have h4 : l' = A.flatten ++ (s ++ B.flatten) := by rw [← e2, hAB]; simp
        refine isPiece hj.symm hs2 ?_ ?_ fun d hd => h3 d (hst.subset hd)
        · rw [h4] at hch
          exact (isChain_append.1 (isChain_append.1 hch).2.1).1
        · intro d hd
          exact (inside_of_run hr1).1 d (by rw [h4]; simp [hd])
      · rw [← e2]
        clear e1 e2 e3
        induction L' with
        | nil => rfl
        | cons s L' ih =>
          simp only [ne_eq, decide_not] at ih ⊢
          by_cases hs : s = [] <;> simp [hs, ih]
    · -- the first and the last edge cancel
      obtain ⟨m, rfl⟩ := exists_strip (sys C hC).rev_rev SimpleGraph.Dart.symm_ne hred hc
      obtain ⟨y, h1, h2⟩ := RelSys.run_cons.1 hr
      obtain ⟨z, h2, h3⟩ := RelSys.run_append.1 h2
      have h3 := (sys C hC).E_rev (RelSys.run_single.1 h3)
      rw [(sys C hC).rev_rev] at h3
      obtain rfl := (sys C hC).E_fun h1 h3
      obtain ⟨-, y', rfl⟩ := inside_of_run (RelSys.run_single.2 h1)
      have := ih (x := y') (by simp at hl; omega)
        (((sublist_append_left _ _).trans (sublist_cons_self _ _)).trans hs) h2
        (isRed_append.1 hred.tail).1
      subst this
      exact (isChain_cons_cons.1 hred).1 rfl

/-- A path that is read at two positions is in another relator. -/
lemma inside_of_reads {i : F.ι} {x : C i} {z : (sys C hC).P} (hz : z ≠ .inl ⟨i, x⟩)
    {l : List Θ.Dart} (h1 : (sys C hC).Reads (.inl ⟨i, x⟩) l) (h2 : (sys C hC).Reads z l) :
    l = [] ∨ ∃ j ≠ i, F.Inside j l := by
  rcases l with - | ⟨d, l⟩
  · exact Or.inl rfl
  have hf : ∀ {p}, (sys C hC).Reads p (d :: l) → (sys C hC).Reads p [d] := fun ⟨_, h⟩ => by
    obtain ⟨w, h, -⟩ := RelSys.run_cons.1 h
    exact ⟨w, RelSys.run_single.2 h⟩
  obtain ⟨i', j, x', y, e, rfl, hij⟩ := two_reads hz.symm (hf h1) (hf h2)
  obtain rfl : i = i' := congrArg Sigma.fst (Sum.inl.inj e)
  obtain ⟨_, h2⟩ := h2
  exact Or.inr ⟨j, hij.symm, (inside_of_run h2).1⟩

/-- A closed path in a relator that is a product of fewer than `p` pieces is freely trivial. The
pieces are given by the paths and by the second positions. -/
lemma Short.red_eq_nil {p : ℕ} {P : List Θ.Dart → Prop} (h : F.Short C hC p P)
    {x : (sys C hC).P} {L : List (List Θ.Dart)} (hL : L.length < p)
    (hr : (sys C hC).Run x L.flatten x)
    (hg : ∀ s ∈ L, ∃ y z, (sys C hC).rel y = (sys C hC).rel x ∧ z ≠ y ∧ (sys C hC).Reads y s ∧
      (sys C hC).Reads z s) : red (sys C hC).rev L.flatten = [] := by
  rcases x with ⟨i, x⟩ | ⟨d, hd⟩
  · refine h.eq_nil hL (i := i) (fun s hs => ?_) _ le_rfl (red_sublist _) hr.red (isRed_red _)
    obtain ⟨y, z, h1, h2, h3, h4⟩ := hg s hs
    rcases y with ⟨j, y⟩ | y
    · obtain rfl : j = i := congrArg Subtype.val (Sum.inl.inj h1)
      exact inside_of_reads h2 h3 h4
    · cases h1
  · exact red_edge hr.red (isRed_red _)

theorem Short.c6 {P : List Θ.Dart → Prop} (h : F.Short C hC 6 P) : (sys C hC).C6 := by
  intro x₀ x₁ x₂ x₃ x₄ z₀ z₁ z₂ z₃ z₄ a b c d e h0 h1 h2 h3 h4 n0 n1 n2 n3 n4 r0 r1 r2 r3 r4
  have hr := h0.append (h1.append (h2.append (h3.append h4)))
  have := h.red_eq_nil (x := x₀) (L := [a, b, c, d, e]) (by simp) (by simpa using hr) (by
    intro s hs
    simp only [mem_cons, not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨x₀, z₀, rfl, n0, ⟨_, h0⟩, r0⟩
    · exact ⟨x₁, z₁, h0.rel.symm, n1, ⟨_, h1⟩, r1⟩
    · exact ⟨x₂, z₂, (h0.append h1).rel.symm, n2, ⟨_, h2⟩, r2⟩
    · exact ⟨x₃, z₃, (h3.append h4).rel, n3, ⟨_, h3⟩, r3⟩
    · exact ⟨x₄, z₄, h4.rel, n4, ⟨_, h4⟩, r4⟩)
  simpa using this

theorem Short.three {P : List Θ.Dart → Prop} (h : F.Short C hC 4 P)
    {x₀ x₁ x₂ z₀ z₁ z₂ : (sys C hC).P} {a b c : List Θ.Dart} (h0 : (sys C hC).Run x₀ a x₁)
    (h1 : (sys C hC).Run x₁ b x₂) (h2 : (sys C hC).Run x₂ c x₀) (n0 : z₀ ≠ x₀) (n1 : z₁ ≠ x₁)
    (n2 : z₂ ≠ x₂) (r0 : (sys C hC).Reads z₀ a) (r1 : (sys C hC).Reads z₁ b)
    (r2 : (sys C hC).Reads z₂ c) : red (sys C hC).rev (a ++ (b ++ c)) = [] := by
  have hr := h0.append (h1.append h2)
  have := h.red_eq_nil (x := x₀) (L := [a, b, c]) (by simp) (by simpa using hr) (by
    intro s hs
    simp only [mem_cons, not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨x₀, z₀, rfl, n0, ⟨_, h0⟩, r0⟩
    · exact ⟨x₁, z₁, h0.rel.symm, n1, ⟨_, h1⟩, r1⟩
    · exact ⟨x₂, z₂, h2.rel, n2, ⟨_, h2⟩, r2⟩)
  simpa using this

end RelatorFamily

end PropA
