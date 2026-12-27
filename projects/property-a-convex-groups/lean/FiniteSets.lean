import Challenge

/-!
# Section 2.4: from probabilities to pointed finite sets

The counts are `⌊N μ_x(z)⌋`, plus one at `x`. The paper first corrects the counts so that they
sum to `N`. The estimate below does not need that correction.
-/

open Set Metric Finset
open scoped symmDiff

universe u

namespace PropA

variable {Z : Type u}

open Classical in
/-- Initial segments `{1, …, c z}` in the columns over `T`. -/
noncomputable def columns (T : Finset Z) (N : ℕ) (c : Z → ℕ) : Finset (Z × ℕ) :=
  (T ×ˢ Finset.Icc 1 N).filter fun p => p.2 ≤ c p.1

lemma mem_columns {T : Finset Z} {N : ℕ} {c : Z → ℕ} {p : Z × ℕ} :
    p ∈ columns T N c ↔ p.1 ∈ T ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.2 ≤ c p.1 := by
  simp [columns, and_assoc]

lemma card_columns {T : Finset Z} {N : ℕ} {c : Z → ℕ} (h : ∀ z ∈ T, c z ≤ N) :
    (columns T N c).card = ∑ z ∈ T, c z := by
  classical
  rw [columns, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 N).filter (fun i => i ≤ c z) = Finset.Icc 1 (c z) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
    have := h z hz
    omega
  simp [this]

open Classical in
lemma card_symmDiff_columns_le {T T' : Finset Z} {N : ℕ} {c c' : Z → ℕ}
    (hc : ∀ z ∉ T, c z = 0) (hc' : ∀ z ∉ T', c' z = 0) :
    (((columns T N c) ∆ (columns T' N c')).card : ℝ) ≤
      ∑ z ∈ T ∪ T', |(c z : ℝ) - c' z| := by
  have hsub : (columns T N c) ∆ (columns T' N c') ⊆
      ((T ∪ T') ×ˢ Finset.Icc 1 N).filter fun p => min (c p.1) (c' p.1) < p.2 ∧
        p.2 ≤ max (c p.1) (c' p.1) := by
    intro p hp
    rw [Finset.mem_symmDiff, mem_columns, mem_columns] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_Icc]
    rcases hp with ⟨⟨h1, h2, h3, h4⟩, h5⟩ | ⟨⟨h1, h2, h3, h4⟩, h5⟩
    · refine ⟨⟨Or.inl h1, h2, h3⟩, ?_, le_max_of_le_left h4⟩
      by_cases hT : p.1 ∈ T'
      · have : ¬ p.2 ≤ c' p.1 := fun h => h5 ⟨hT, h2, h3, h⟩
        exact min_lt_of_right_lt (by omega)
      · rw [hc' _ hT]; simp; omega
    · refine ⟨⟨Or.inr h1, h2, h3⟩, ?_, le_max_of_le_right h4⟩
      by_cases hT : p.1 ∈ T
      · have : ¬ p.2 ≤ c p.1 := fun h => h5 ⟨hT, h2, h3, h⟩
        exact min_lt_of_left_lt (by omega)
      · rw [hc _ hT]; simp; omega
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.card_filter]
  have h1 : (Finset.Icc 1 N).filter (fun i => min (c z) (c' z) < i ∧ i ≤ max (c z) (c' z)) ⊆
      Finset.Ioc (min (c z) (c' z)) (max (c z) (c' z)) := by
    intro i hi; simpa using (Finset.mem_filter.1 hi).2
  refine (Nat.cast_le.2 (Finset.card_le_card h1)).trans ?_
  rw [Nat.card_Ioc, Nat.cast_sub min_le_max, Nat.cast_max, Nat.cast_min, max_sub_min_eq_abs']

variable [MetricSpace Z]

/-- On a uniformly locally finite space, the probability form of Property A gives the pointed
finite set form. -/
theorem PropertyA.finiteSets (hZ : UniformlyLocallyFinite Z) (hA : PropertyA Z) :
    PropertyAFiniteSets Z := by
  classical
  intro R hR ε hε
  set δ : ℝ := min 1 ε / 8 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by rw [hδdef]; linarith [min_le_left 1 ε]
  have hδε : δ ≤ ε / 8 := by rw [hδdef]; linarith [min_le_right 1 ε]
  obtain ⟨S₀, μ, hμ0, hμ1, hμS, hμR⟩ := hA R hR δ hδ
  set S := max S₀ 0
  obtain ⟨M, hM⟩ := hZ S
  have hfin : ∀ x : Z, (closedBall x S).Finite := fun x =>
    Set.finite_of_encard_le_coe (hM x)
  let T : Z → Finset Z := fun x => (hfin x).toFinset
  have hT : ∀ x z, z ∈ T x ↔ dist z x ≤ S := fun x z => by simp [T]
  have hTM : ∀ x, (T x).card ≤ M := fun x => by
    have := hM x
    rw [(hfin x).encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  have hxT : ∀ x, x ∈ T x := fun x => (hT x x).2 (by simp [S])
  have hμT : ∀ x, ∀ z ∉ T x, μ x z = 0 := fun x z hz => by
    by_contra h
    have := hμS x (show z ∈ Function.support (μ x) from h)
    exact hz ((hT x z).2 ((mem_closedBall.1 this).trans (le_max_left _ _)))
  have hsum : ∀ x, ∑ z ∈ T x, μ x z = 1 := fun x => by
    rw [← (hμ1 x).tsum_eq, tsum_eq_sum (hμT x)]
  have hμle : ∀ x z, μ x z ≤ 1 := fun x z => le_hasSum (hμ1 x) z fun j _ => hμ0 x j
  obtain ⟨N, hN⟩ := exists_nat_ge ((4 * M + 4) / δ)
  rw [div_le_iff₀ hδ] at hN
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hN
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith
  let c : Z → Z → ℕ := fun x z => ⌊N * μ x z⌋₊ + if z = x then 1 else 0
  have hc0 : ∀ x, ∀ z ∉ T x, c x z = 0 := fun x z hz => by
    have : z ≠ x := fun h => hz (h ▸ hxT x)
    simp [c, hμT x z hz, this]
  have hcN : ∀ x z, c x z ≤ N + 1 := fun x z => by
    have h1 : ⌊N * μ x z⌋₊ ≤ N := by
      refine Nat.floor_le_of_le ?_
      nlinarith [hμle x z]
    simp only [c]; split_ifs <;> omega
  let A : Z → Finset (Z × ℕ) := fun x => columns (T x) (N + 1) (c x)
  -- lower bound for the size of one set
  have hcard : ∀ x, (N : ℝ) - M ≤ (A x).card := fun x => by
    rw [card_columns fun z _ => hcN x z, Nat.cast_sum]
    calc (N : ℝ) - M ≤ ∑ z ∈ T x, (N * μ x z - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
          have : ((T x).card : ℝ) ≤ M := by exact_mod_cast hTM x
          simp; linarith
      _ ≤ ∑ z ∈ T x, (c x z : ℝ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have := Nat.lt_floor_add_one (N * μ x z)
          simp only [c]; push_cast
          split_ifs <;> norm_num <;> linarith
  -- upper bound for the symmetric difference
  have hsymm : ∀ x y, dist x y ≤ R → (((A x) ∆ (A y)).card : ℝ) ≤ N * δ + 2 * M + 2 := by
    intro x y hxy
    refine (card_symmDiff_columns_le (hc0 x) (hc0 y)).trans ?_
    have h1 : ∀ z, |(c x z : ℝ) - c y z| ≤ N * |μ x z - μ y z| +
        ((if z ∈ T x then 1 else 0) + (if z ∈ T y then 1 else 0)) +
        ((if z = x then 1 else 0) + (if z = y then 1 else 0)) := by
      intro z
      have e1 : |((⌊N * μ x z⌋₊ : ℕ) : ℝ) - (⌊N * μ y z⌋₊ : ℕ)| ≤ N * |μ x z - μ y z| +
          ((if z ∈ T x then 1 else 0) + (if z ∈ T y then 1 else 0)) := by
        by_cases hx : z ∈ T x ∨ z ∈ T y
        · have hone : (1 : ℝ) ≤
              (if z ∈ T x then 1 else 0) + (if z ∈ T y then 1 else 0) := by
            rcases hx with h | h <;> simp only [h, ite_true] <;> split_ifs <;> norm_num
          have a1 := Nat.floor_le (mul_nonneg hNpos.le (hμ0 x z))
          have a2 := Nat.floor_le (mul_nonneg hNpos.le (hμ0 y z))
          have a3 := Nat.lt_floor_add_one (N * μ x z)
          have a4 := Nat.lt_floor_add_one (N * μ y z)
          have a5 : N * |μ x z - μ y z| = |N * μ x z - N * μ y z| := by
            rw [← mul_sub, abs_mul, abs_of_pos hNpos]
          rw [a5]
          have a6 := le_abs_self (N * μ x z - N * μ y z)
          have a7 := neg_abs_le (N * μ x z - N * μ y z)
          rw [abs_le]; constructor <;> linarith
        · push Not at hx
          simp [hμT x z hx.1, hμT y z hx.2, hx.1, hx.2]
      have e2 : |(if z = x then (1 : ℝ) else 0) - (if z = y then 1 else 0)| ≤
          (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
        split_ifs <;> norm_num
      have e3 : (c x z : ℝ) - c y z =
          (((⌊N * μ x z⌋₊ : ℕ) : ℝ) - (⌊N * μ y z⌋₊ : ℕ)) +
          ((if z = x then (1 : ℝ) else 0) - (if z = y then 1 else 0)) := by
        simp only [c]; push_cast; ring
      rw [e3]
      exact (abs_add_le _ _).trans (add_le_add e1 e2)
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have s1 : ∑ z ∈ T x ∪ T y, |μ x z - μ y z| ≤ δ := by
      refine le_trans ?_ (hμR x y hxy).le
      rw [tsum_eq_sum (s := T x ∪ T y)]
      intro z hz
      rw [Finset.mem_union, not_or] at hz
      simp [hμT x z hz.1, hμT y z hz.2]
    have s2 : ∑ z ∈ T x ∪ T y, (if z ∈ T x then (1 : ℝ) else 0) ≤ M := by
      rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
      simpa using (by exact_mod_cast hTM x : ((T x).card : ℝ) ≤ M)
    have s3 : ∑ z ∈ T x ∪ T y, (if z ∈ T y then (1 : ℝ) else 0) ≤ M := by
      rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
      simpa using (by exact_mod_cast hTM y : ((T y).card : ℝ) ≤ M)
    have s4 : ∀ w : Z, ∑ z ∈ T x ∪ T y, (if z = w then (1 : ℝ) else 0) ≤ 1 := fun w => by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have := s4 x
    have := s4 y
    have : (N : ℝ) * ∑ z ∈ T x ∪ T y, |μ x z - μ y z| ≤ N * δ := by gcongr
    linarith
  refine ⟨S, fun x => (A x : Set (Z × ℕ)), fun x => (A x).finite_toSet, fun x => ?_,
    fun x p hp => ?_, fun x y hxy => ?_⟩
  · refine mem_columns.2 ⟨hxT x, le_refl _, by omega, ?_⟩
    simp [c]
  · exact mem_closedBall.2 ((hT x p.1).1 (mem_columns.1 hp).1)
  · have hcap : ((A x : Set (Z × ℕ)) ∩ A y).ncard = (A x ∩ A y).card := by
      rw [← Finset.coe_inter, Set.ncard_coe_finset]
    have hsd : ((A x : Set (Z × ℕ)) ∆ (A y : Set (Z × ℕ))).ncard = ((A x) ∆ (A y)).card := by
      rw [← Finset.coe_symmDiff, Set.ncard_coe_finset]
    rw [hcap, hsd]
    have hD := hsymm x y hxy
    -- `|A| + |B| = 2 |A ∩ B| + |A ∆ B|`
    have hcount : (A x).card + (A y).card = 2 * (A x ∩ A y).card + ((A x) ∆ (A y)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (A x) (A y)
      have h2 := Finset.card_sdiff_add_card_inter (A y) (A x)
      have h3 : ((A x) ∆ (A y)).card = (A x \ A y).card + (A y \ A x).card := by
        rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint]
        exact disjoint_sdiff_sdiff
      rw [Finset.inter_comm (A y)] at h2
      omega
    have hcount' : ((A x).card : ℝ) + (A y).card =
        2 * (A x ∩ A y).card + ((A x) ∆ (A y)).card := by exact_mod_cast hcount
    have hx := hcard x
    have hy := hcard y
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hNδ : (N : ℝ) * δ ≤ N / 8 := by nlinarith
    have hI : (N : ℝ) / 2 ≤ (A x ∩ A y).card := by linarith
    have hI0 : (0 : ℝ) < (A x ∩ A y).card := by linarith
    refine ⟨by exact_mod_cast hI0, ?_⟩
    rw [div_lt_iff₀ hI0]
    calc (((A x) ∆ (A y)).card : ℝ) ≤ 2 * (N * δ) := by linarith
      _ ≤ ε * (N / 4) := by nlinarith
      _ < ε * (N / 2) := by gcongr; linarith
      _ ≤ ε * (A x ∩ A y).card := by gcongr

end PropA
