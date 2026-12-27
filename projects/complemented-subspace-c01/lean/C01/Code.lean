import C01.TreeGen
set_option linter.all false

/-! # Codes of trees -/

open Filter Topology Set

noncomputable section

namespace C01

lemma Word.cons_inj {n j n' j' : ℕ} {p p' : ℕ∞} {w w' : Word} :
    Word.cons n j p w = Word.cons n' j' p' w' ↔ n = n' ∧ j = j' ∧ p = p' ∧ w = w' := by
  constructor
  · obtain ⟨⟨s, l⟩, f⟩ := w
    obtain ⟨⟨s', l'⟩, f'⟩ := w'
    intro h
    have h1 := congrArg Sigma.fst h
    simp only [Word.cons, Prod.mk.injEq, List.cons.injEq] at h1
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h1
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    have h3 := Fin.cons_injective2 h2
    exact ⟨rfl, rfl, h3.1, congrArg (Sigma.mk (s, l)) h3.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma Word.weight_cons (n j : ℕ) (p : ℕ∞) (w : Word) :
    (Word.cons n j p w).weight = slotWeight p n * w.weight := by
  obtain ⟨⟨s, l⟩, f⟩ := w
  have h1 : (∏ k : Fin (l.length + 1), slotWeight ((Fin.cons p f : Fin (l.length + 1) → ℕ∞) k)
      (((n, j) :: l).get k).1) = slotWeight p n * ∏ k, slotWeight (f k) (l.get k).1 := by
    rw [Fin.prod_univ_succ]; rfl
  calc (Word.cons n j p ⟨(s, l), f⟩).weight = (if s then 1 else -1) *
        ∏ k : Fin (l.length + 1), slotWeight ((Fin.cons p f : Fin (l.length + 1) → ℕ∞) k)
          (((n, j) :: l).get k).1 := rfl
    _ = slotWeight p n * ((if s then 1 else -1) * ∏ k, slotWeight (f k) (l.get k).1) := by
        rw [h1]; ring

namespace Tree

lemma code_ne_infty (u : Tree) (i : ℕ+) : u.code i ≠ OnePoint.infty ↔ i ∈ u.support := by
  induction u with
  | empty => simp [code, support]
  | leaf s k => simp [code, support]
  | node p n c ih =>
    have h0 : i ∈ (node p n c).support ↔ ∃ j, (c j).code i ≠ OnePoint.infty := by
      rw [support_node, mem_iUnion]; simp_rw [ih]
    rw [h0]
    by_cases h : ∃ j, (c j).code i ≠ OnePoint.infty
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h.choose_spec
      have h1 : (node p n c).code i = OnePoint.map (Word.cons n h.choose p) ((c h.choose).code i) := by
        rw [code, dif_pos h]
      rw [h1, ← hw]
      exact iff_of_true (OnePoint.coe_ne_infty _) h
    · have h1 : (node p n c).code i = OnePoint.infty := by rw [code, dif_neg h]
      exact iff_of_false (fun h2 => h2 h1) h

lemma code_eq_infty (u : Tree) (i : ℕ+) : u.code i = OnePoint.infty ↔ i ∉ u.support := by
  rw [← code_ne_infty, not_not]

lemma child_unique {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible) {i : ℕ+}
    {j k : Fin n} (hj : i ∈ (c j).support) (hk : i ∈ (c k).support) : j = k := by
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact absurd (h.2.2.2.1 j k hjk i hj i hk) (lt_irrefl _)
  · exact hjk
  · exact absurd (h.2.2.2.1 k j hjk i hk i hj) (lt_irrefl _)

lemma code_node {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible) {i : ℕ+} {j : Fin n}
    (hj : i ∈ (c j).support) :
    (node p n c).code i = OnePoint.map (Word.cons n j p) ((c j).code i) := by
  have hex : ∃ j, (c j).code i ≠ OnePoint.infty := ⟨j, (code_ne_infty _ _).2 hj⟩
  rw [code, dif_pos hex, child_unique h ((code_ne_infty _ _).1 hex.choose_spec) hj]

/-- A present index of a vertex: the slot and the word below it. -/
lemma code_node_word {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible) {i : ℕ+}
    (hi : i ∈ (node p n c).support) : ∃ (j : Fin n) (w : Word), i ∈ (c j).support ∧
      (c j).code i = w ∧ (node p n c).code i = (Word.cons n j p w : Word) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hi
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 ((code_ne_infty _ _).2 hj)
  exact ⟨j, w, hj, hw.symm, by rw [code_node h hj, ← hw]; rfl⟩

/-- `F_i` is the linear functional that evaluates the coordinate `i`. -/
lemma coordF_code (i : ℕ+) {u : Tree} (h : u.Admissible) :
    coordF i u.code = lin (fun s k => if k = i then (if s then 1 else -1) else 0) u := by
  induction u with
  | empty => simp [coordF, code, lin]
  | leaf s k =>
    by_cases hk : i = k
    · subst hk; simp [coordF, code, lin, Word.weight]
    · simp [coordF, code, lin, hk, Ne.symm hk]
  | node p n c ih =>
    rw [lin]
    by_cases hi : i ∈ (node p n c).support
    · obtain ⟨j, w, hj, h1, h2⟩ := code_node_word h hi
      rw [Finset.sum_eq_single j, ← ih j (h.2.2.1 j)]
      · simp [coordF, h1, h2, Word.weight_cons]
      · intro k _ hk
        rw [← ih k (h.2.2.1 k), coordF, (code_eq_infty _ _).2 fun hk' => hk (child_unique h hk' hj)]
        simp
      · simp
    · rw [coordF, (code_eq_infty _ _).2 hi, Finset.sum_eq_zero]
      · simp
      · intro k _
        rw [← ih k (h.2.2.1 k), coordF, (code_eq_infty _ _).2 fun hk' => hi (mem_iUnion.2 ⟨k, hk'⟩)]
        simp

lemma abs_coordF_code (i : ℕ+) {u : Tree} (h : u.Admissible) :
    |coordF i u.code| = lin (fun _ k => if k = i then (1 : ℝ) else 0) u := by
  induction u with
  | empty => simp [coordF, code, lin]
  | leaf s k =>
    by_cases hk : i = k
    · subst hk; cases s <;> simp [coordF, code, lin, Word.weight]
    · simp [coordF, code, lin, hk, Ne.symm hk]
  | node p n c ih =>
    rw [lin]
    by_cases hi : i ∈ (node p n c).support
    · obtain ⟨j, w, hj, h1, h2⟩ := code_node_word h hi
      rw [Finset.sum_eq_single j, ← ih j (h.2.2.1 j)]
      · simp [coordF, h1, h2, Word.weight_cons, abs_mul, abs_of_nonneg (slotWeight_nonneg p n)]
      · intro k _ hk
        rw [← ih k (h.2.2.1 k), coordF, (code_eq_infty _ _).2 fun hk' => hk (child_unique h hk' hj)]
        simp
      · simp
    · rw [coordF, (code_eq_infty _ _).2 hi, Finset.sum_eq_zero]
      · simp
      · intro k _
        rw [← ih k (h.2.2.1 k), coordF, (code_eq_infty _ _).2 fun hk' => hi (mem_iUnion.2 ⟨k, hk'⟩)]
        simp

lemma code_restrict (J : Finset ℕ+) {u : Tree} (h : u.Admissible) :
    (u.restrict J).code = restrictCode J u.code := by
  induction u with
  | empty => funext i; simp [restrict, code, restrictCode]
  | leaf s k =>
    funext i
    by_cases hk : k ∈ J
    · by_cases hi : i = k
      · subst hi; simp [restrict, code, restrictCode, hk]
      · simp [restrict, code, restrictCode, hk, hi]
    · by_cases hi : i = k
      · subst hi; simp [restrict, code, restrictCode, hk]
      · simp [restrict, code, restrictCode, hk, hi]
  | node p n c ih =>
    funext i
    have h' := h.restrict (J : Set ℕ+)
    by_cases hi : i ∈ ((node p n c).restrict J).support
    · have hi' := hi
      rw [support_restrict] at hi'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hi'.1
      have hj' : i ∈ ((c j).restrict J).support := by rw [support_restrict]; exact ⟨hj, hi'.2⟩
      have hiJ : i ∈ J := hi'.2
      rw [restrict, code_node h' hj', ih j (h.2.2.1 j), restrictCode, restrictCode, if_pos hiJ,
        if_pos hiJ, code_node h hj]
    · rw [(code_eq_infty _ _).2 hi]
      rw [support_restrict] at hi
      by_cases hiJ : i ∈ J
      · rw [restrictCode, if_pos hiJ, (code_eq_infty _ _).2 fun h => hi ⟨h, hiJ⟩]
      · rw [restrictCode, if_neg hiJ]

lemma Admissible.normal {u : Tree} (h : u.Admissible) : u.normal.Admissible ∧ Sub u.normal u := by
  induction u with
  | empty => exact ⟨trivial, Sub.refl _⟩
  | leaf s i => exact ⟨trivial, Sub.refl _⟩
  | node p n c ih =>
    by_cases hu : (node p n c).support = ∅
    · rw [Tree.normal, if_pos hu]; exact ⟨trivial, sub_empty _⟩
    · rw [Tree.normal, if_neg hu]
      exact ⟨h.map (fun j => (ih j (h.2.2.1 j)).1) fun j => (ih j (h.2.2.1 j)).2,
        sub_node fun j => (ih j (h.2.2.1 j)).2⟩

lemma code_normal {u : Tree} (h : u.Admissible) : u.normal.code = u.code := by
  induction u with
  | empty => rfl
  | leaf s i => rfl
  | node p n c ih =>
    by_cases hu : (node p n c).support = ∅
    · rw [normal, if_pos hu]; funext i
      rw [(code_eq_infty (node p n c) _).2 (by simp [hu]), code]
    · funext i
      by_cases hi : i ∈ (node p n c).support
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hi
        have h' := h.normal.1
        rw [normal, if_neg hu] at h' ⊢
        have hj' : i ∈ (c j).normal.support := by rwa [support_normal]
        rw [code_node h' hj', code_node h hj, ih j (h.2.2.1 j)]
      · rw [(code_eq_infty _ _).2 hi, (code_eq_infty _ _).2 (by rwa [support_normal])]

lemma support_eq_of_code_eq {u v : Tree} (h : u.code = v.code) : u.support = v.support := by
  ext i; rw [← code_ne_infty, ← code_ne_infty, h]

/-- The code determines the tree up to invisible subtrees. -/
theorem normal_eq_of_code_eq (u : Tree) : ∀ v : Tree, u.Admissible → v.Admissible → u.code = v.code →
    u.normal = v.normal := by
  induction u with
  | empty =>
    intro v _ _ h
    rw [normal_eq_empty (support_eq_of_code_eq h).symm]; rfl
  | leaf s i =>
    intro v _ hv h
    have hi : i ∈ v.support := by rw [← support_eq_of_code_eq h]; rfl
    cases v with
    | empty => cases hi
    | leaf s' i' =>
      obtain rfl : i = i' := hi
      have h1 := congrFun h i
      simp only [code, if_true] at h1
      have h2 := congrArg Sigma.fst (OnePoint.coe_injective h1)
      simp at h2; rw [h2]
    | node p n c =>
      obtain ⟨j, w, _, _, h2⟩ := code_node_word hv hi
      have h1 := congrFun h i
      rw [h2] at h1
      simp only [code, if_true] at h1
      have h2 := congrArg Sigma.fst (OnePoint.coe_injective h1)
      simp [Word.cons] at h2
  | node p n c ih =>
    intro v hu hv h
    by_cases hs : (node p n c).support = ∅
    · rw [normal_eq_empty hs, normal_eq_empty ((support_eq_of_code_eq h).symm.trans hs)]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hs
      have hi' := hi
      rw [support_eq_of_code_eq h] at hi'
      obtain ⟨j, w, _, _, h2⟩ := code_node_word hu hi
      have h1 := congrFun h i
      rw [h2] at h1
      cases v with
      | empty => cases hi'
      | leaf s' i' =>
        obtain rfl : i = i' := hi'
        simp only [code, if_true] at h1
        have h2 := congrArg Sigma.fst (OnePoint.coe_injective h1)
        simp [Word.cons] at h2
      | node p' n' c' =>
        obtain ⟨j', w', _, _, h2'⟩ := code_node_word hv hi'
        rw [h2'] at h1
        obtain ⟨rfl, _, rfl, _⟩ := Word.cons_inj.1 (OnePoint.coe_injective h1)
        refine normal_node_congr fun k => ih k _ (hu.2.2.1 k) (hv.2.2.1 k) ?_
        funext i
        by_cases h3 : i ∈ (node p n c).support
        · obtain ⟨j, w, hj, hw, hc⟩ := code_node_word hu h3
          have h4 := h3
          rw [support_eq_of_code_eq h] at h4
          obtain ⟨j', w', hj', hw', hc'⟩ := code_node_word hv h4
          have h5 := congrFun h i
          rw [hc, hc'] at h5
          obtain ⟨_, h6, _, rfl⟩ := Word.cons_inj.1 (OnePoint.coe_injective h5)
          obtain rfl : j = j' := Fin.ext h6
          by_cases hk : k = j
          · rw [hk, hw, hw']
          · rw [(code_eq_infty _ _).2 fun h => hk (child_unique hu h hj),
              (code_eq_infty _ _).2 fun h => hk (child_unique hv h hj')]
        · have h4 := h3
          rw [support_eq_of_code_eq h] at h4
          rw [(code_eq_infty _ _).2 fun h => h3 (mem_iUnion.2 ⟨k, h⟩),
            (code_eq_infty _ _).2 fun h => h4 (mem_iUnion.2 ⟨k, h⟩)]

/-- A function of the code does not see invisible subtrees, on admissible trees. -/
lemma expectation_congr_code {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {H : (ℕ+ → Letter) → V} {u v : Tree} (hu : u.Admissible) (hv : v.Admissible) (h : u.code = v.code)
    (t : ℝ) : expectation t (fun u => H u.code) u = expectation t (fun u => H u.code) v := by
  have h1 : ∀ w ∈ {u : Tree | u.Admissible}, (fun u : Tree => H u.code) w =
      (fun u : Tree => H u.normal.code) w := fun w hw => by simp only [code_normal hw]
  have h2 : Blind fun u : Tree => H u.normal.code := fun u => by simp only [normal_normal]
  rw [expectation_eq, expectation_eq, Chain.semi_congr good h1 hu, Chain.semi_congr good h1 hv,
    ← expectation_eq, ← expectation_eq, expectation_normal h2 u, expectation_normal h2 v,
    normal_eq_of_code_eq u v hu hv h]

end Tree

end C01
 
