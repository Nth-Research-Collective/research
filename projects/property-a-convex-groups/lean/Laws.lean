import Rows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finsupp.BigOperators

/-!
# Section 2.3: terminal laws and the affinity estimate

`step j x` moves a law from level `j` to level `j - 1`, and `run n x k` makes `k` steps, from
level `n + k` to level `n`. The affinity of two laws loses at most `t_j = K² r² / (2 j²)` at
level `j`.
-/

open Finset

universe u

namespace PropA

namespace DescentSystem

variable {Z : Type u} [MetricSpace Z] (S : DescentSystem Z)

open Classical in
/-- One step of the recursion: `μ_{j-1}(z) = ∑_p μ_j(p) P_j^x(p,z)`. -/
noncomputable def step (j : ℕ) (x : Z) (ν : Z →₀ ℝ) : Z →₀ ℝ :=
  Finsupp.onFinset
    ((ν.support.biUnion S.T).filter fun z => ∑ p ∈ ν.support, ν p * S.w j p x z ^ 2 ≠ 0)
    (fun z => if z ∈ ν.support.biUnion S.T then ∑ p ∈ ν.support, ν p * S.w j p x z ^ 2 else 0)
    (by intro z hz; by_cases h : z ∈ ν.support.biUnion S.T <;> simp_all)

lemma step_apply {j : ℕ} (hj : S.n₀ < j) (x : Z) (ν : Z →₀ ℝ) (z : Z) :
    S.step j x ν z = ∑ p ∈ ν.support, ν p * S.w j p x z ^ 2 := by
  classical
  simp only [step, Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · refine (Finset.sum_eq_zero fun p hp => ?_).symm
    have : S.w j p x z = 0 := by
      by_contra hw
      exact h (Finset.mem_biUnion.2 ⟨p, hp, S.mem_T_of_w hj hw⟩)
    simp [this]

lemma step_eq_zero (j : ℕ) (x : Z) (ν : Z →₀ ℝ) {z : Z}
    (hz : ∀ p ∈ ν.support, z ∉ S.T p) : S.step j x ν z = 0 := by
  classical
  rw [step, Finsupp.onFinset_apply]
  exact ite_eq_right (by simpa only [Finset.mem_biUnion, not_exists, not_and] using hz)

/-- `ν` is a probability law at level `j` for the point `x`. -/
structure IsLaw (j : ℕ) (x : Z) (ν : Z →₀ ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ ν p
  sum_eq : ∑ p ∈ ν.support, ν p = 1
  a_le : ∀ p ∈ ν.support, S.a x p ≤ j

lemma IsLaw.single {j : ℕ} {x o : Z} (h : S.a x o ≤ j) : S.IsLaw j x (Finsupp.single o 1) := by
  classical
  refine ⟨fun p => ?_, ?_, fun p hp => ?_⟩
  · by_cases hp : o = p <;> simp [hp]
  · rw [Finsupp.support_single _ one_ne_zero]; simp
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
    exact hp ▸ h

lemma IsLaw.step {S : DescentSystem Z} {j : ℕ} (hj : S.n₀ ≤ j) {x : Z} {ν : Z →₀ ℝ}
    (h : S.IsLaw (j + 1) x ν) : S.IsLaw j x (S.step (j + 1) x ν) := by
  classical
  have hj' : S.n₀ < j + 1 := by omega
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · rw [S.step_apply hj']
    exact Finset.sum_nonneg fun p _ => mul_nonneg (h.nonneg p) (sq_nonneg _)
  · have hsub : (S.step (j + 1) x ν).support ⊆ ν.support.biUnion S.T := by
      intro z hz
      by_contra hz'
      exact (Finsupp.mem_support_iff.1 hz) (S.step_eq_zero _ _ _ fun p hp h =>
        hz' (Finset.mem_biUnion.2 ⟨p, hp, h⟩))
    rw [Finset.sum_subset hsub fun z _ hz => Finsupp.notMem_support_iff.1 hz]
    simp_rw [S.step_apply hj']
    rw [Finset.sum_comm, ← h.sum_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ z ∈ ν.support.biUnion S.T, S.w (j + 1) p x z ^ 2 = 1 := by
      rw [← S.sum_w_sq hj' (h.a_le p hp)]
      symm
      refine Finset.sum_subset (Finset.subset_biUnion_of_mem S.T hp) fun z _ hz => ?_
      have : S.w (j + 1) p x z = 0 := by
        by_contra hw; exact hz (S.mem_T_of_w hj' hw)
      simp [this]
    rw [h1, mul_one]
  · rw [Finsupp.mem_support_iff, S.step_apply hj'] at hz
    obtain ⟨p, hp, hpz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hw : S.w (j + 1) p x z ≠ 0 := fun h0 => hpz (by simp [h0])
    have := S.a_le_of_w hj' (h.a_le p hp) hw
    push_cast at this
    linarith

/-- The affinity `∑ √μ(p) √ν(p)`. -/
noncomputable def aff (μ ν : Z →₀ ℝ) : ℝ := ∑ p ∈ μ.support, √(μ p) * √(ν p)

omit [MetricSpace Z] in
lemma aff_eq_sum {μ ν : Z →₀ ℝ} {A : Finset Z} (h : μ.support ⊆ A) :
    aff μ ν = ∑ p ∈ A, √(μ p) * √(ν p) := by
  refine Finset.sum_subset h fun p _ hp => ?_
  simp [Finsupp.notMem_support_iff.1 hp]

omit [MetricSpace Z] in
lemma aff_nonneg (μ ν : Z →₀ ℝ) : 0 ≤ aff μ ν :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma aff_le_one {j : ℕ} {x y : Z} {μ ν : Z →₀ ℝ} (hμ : S.IsLaw j x μ) (hν : S.IsLaw j y ν) :
    aff μ ν ≤ 1 := by
  classical
  rw [aff_eq_sum (Finset.subset_union_left (s₂ := ν.support))]
  refine (Real.sum_sqrt_mul_sqrt_le _ hμ.nonneg hν.nonneg).trans ?_
  rw [← Finset.sum_subset Finset.subset_union_left fun p _ hp => Finsupp.notMem_support_iff.1 hp,
    ← Finset.sum_subset Finset.subset_union_right fun p _ hp => Finsupp.notMem_support_iff.1 hp,
    hμ.sum_eq, hν.sum_eq]
  simp

/-- `A_{j-1} ≥ (1 - t_j) A_j`. The factor may be negative. -/
lemma aff_step {j : ℕ} (hj : S.n₀ < j) {x y : Z} {μ ν : Z →₀ ℝ} (hμ : S.IsLaw j x μ)
    (hν : S.IsLaw j y ν) :
    (1 - S.K ^ 2 * dist x y ^ 2 / (2 * j ^ 2)) * aff μ ν ≤ aff (S.step j x μ) (S.step j y ν) := by
  classical
  set t := 1 - S.K ^ 2 * dist x y ^ 2 / (2 * j ^ 2)
  set A := μ.support ∪ ν.support
  set U := A.biUnion S.T
  have hs : (S.step j x μ).support ⊆ U := by
    intro z hz
    by_contra hz'
    exact (Finsupp.mem_support_iff.1 hz) (S.step_eq_zero _ _ _ fun p hp h =>
      hz' (Finset.mem_biUnion.2 ⟨p, Finset.mem_union_left _ hp, h⟩))
  have e1 : ∀ z, S.step j x μ z = ∑ p ∈ A, μ p * S.w j p x z ^ 2 := fun z => by
    rw [S.step_apply hj]
    refine Finset.sum_subset Finset.subset_union_left fun p _ hp => ?_
    simp [Finsupp.notMem_support_iff.1 hp]
  have e2 : ∀ z, S.step j y ν z = ∑ p ∈ A, ν p * S.w j p y z ^ 2 := fun z => by
    rw [S.step_apply hj]
    refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
    simp [Finsupp.notMem_support_iff.1 hp]
  rw [aff_eq_sum hs, aff_eq_sum (Finset.subset_union_left (s₂ := ν.support)), Finset.mul_sum]
  calc ∑ p ∈ A, t * (√(μ p) * √(ν p))
      ≤ ∑ p ∈ A, ∑ z ∈ U, √(μ p * S.w j p x z ^ 2) * √(ν p * S.w j p y z ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have e3 : ∀ z, √(μ p * S.w j p x z ^ 2) * √(ν p * S.w j p y z ^ 2) =
            √(μ p) * √(ν p) * (S.w j p x z * S.w j p y z) := fun z => by
          rw [Real.sqrt_mul (hμ.nonneg p), Real.sqrt_mul (hν.nonneg p),
            Real.sqrt_sq (S.w_nonneg _ _ _ _), Real.sqrt_sq (S.w_nonneg _ _ _ _)]
          ring
        simp_rw [e3]
        rw [← Finset.mul_sum, mul_comm t]
        by_cases h0 : μ p = 0 ∨ ν p = 0
        · rcases h0 with h0 | h0 <;> simp [h0]
        · push Not at h0
          have hx := hμ.a_le p (Finsupp.mem_support_iff.2 h0.1)
          have hy := hν.a_le p (Finsupp.mem_support_iff.2 h0.2)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (S.le_sum_w_mul hj hx hy).trans (le_of_eq ?_)
          refine Finset.sum_subset (Finset.subset_biUnion_of_mem S.T hp) fun z _ hz => ?_
          have : S.w j p x z = 0 := by
            by_contra hw; exact hz (S.mem_T_of_w hj hw)
          simp [this]
    _ = ∑ z ∈ U, ∑ p ∈ A, √(μ p * S.w j p x z ^ 2) * √(ν p * S.w j p y z ^ 2) :=
        Finset.sum_comm
    _ ≤ ∑ z ∈ U, √(S.step j x μ z) * √(S.step j y ν z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [e1, e2]
        exact Real.sum_sqrt_mul_sqrt_le _ (fun p => mul_nonneg (hμ.nonneg p) (sq_nonneg _))
          (fun p => mul_nonneg (hν.nonneg p) (sq_nonneg _))

/-- Near the center the step does not move the point mass. -/
lemma step_single {j : ℕ} (hj : S.n₀ < j) {x o : Z} (hx : S.a x o ≤ j)
    (hd : dist x o ≤ j / S.H) : S.step j x (Finsupp.single o 1) = Finsupp.single o 1 := by
  classical
  ext z
  rw [S.step_apply hj, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton]
  by_cases hz : z = o
  · subst hz; simp [S.w_center hj hx hd]
  · simp [S.w_stationary hj hd hz, Ne.symm hz]

/-- `k` steps, from level `n + k` to level `n`. -/
noncomputable def run (n : ℕ) (x : Z) : ℕ → (Z →₀ ℝ) → (Z →₀ ℝ)
  | 0, ν => ν
  | k + 1, ν => run n x k (S.step (n + k + 1) x ν)

lemma isLaw_run {n : ℕ} (hn : S.n₀ ≤ n) {x : Z} (k : ℕ) :
    ∀ {ν : Z →₀ ℝ}, S.IsLaw (n + k) x ν → S.IsLaw n x (S.run n x k ν) := by
  induction k with
  | zero => intro ν h; exact h
  | succ k ih => intro ν h; exact ih (IsLaw.step (by omega) h)

lemma K_nonneg : 0 ≤ S.K := by
  have := S.H_pos
  unfold K; positivity

/-- Estimate (4) in affinity form, for arbitrary distances. -/
lemma aff_run_ge {n : ℕ} (hn : S.n₀ ≤ n) {x y : Z} (k : ℕ) :
    ∀ {μ ν : Z →₀ ℝ}, S.IsLaw (n + k) x μ → S.IsLaw (n + k) y ν →
      aff μ ν - S.K ^ 2 * dist x y ^ 2 / 2 * ((n : ℝ)⁻¹ - ((n + k : ℕ) : ℝ)⁻¹) ≤
        aff (S.run n x k μ) (S.run n y k ν) := by
  have hn1 : 1 ≤ n := S.one_le_n₀.trans hn
  induction k with
  | zero => intro μ ν _ _; simp [run]
  | succ k ih =>
    intro μ ν hμ hν
    have hj : S.n₀ < n + k + 1 := by omega
    have h1 := ih (IsLaw.step (j := n + k) (by omega) hμ) (IsLaw.step (j := n + k) (by omega) hν)
    have h2 := S.aff_step hj hμ hν
    have h3 := S.aff_le_one hμ hν
    have h4 := aff_nonneg μ ν
    refine le_trans ?_ h1
    set c := S.K ^ 2 * dist x y ^ 2
    have hc : 0 ≤ c := by positivity
    have hm : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k)
    have e : (((n + k + 1 : ℕ) : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have h5 : c / (2 * ((n + k + 1 : ℕ) : ℝ) ^ 2) ≤
        c / 2 * (((n + k : ℕ) : ℝ)⁻¹ - ((n + k + 1 : ℕ) : ℝ)⁻¹) := by
      rw [e]
      set m := ((n + k : ℕ) : ℝ)
      have h6 : m⁻¹ - (m + 1)⁻¹ = 1 / (m * (m + 1)) := by field_simp; ring
      rw [h6, div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left hc (by positivity)
      nlinarith
    have h7 : 0 ≤ c / (2 * ((n + k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have h8 : c / (2 * ((n + k + 1 : ℕ) : ℝ) ^ 2) * aff μ ν ≤
        c / (2 * ((n + k + 1 : ℕ) : ℝ) ^ 2) := by nlinarith
    have h9 : (((n + (k + 1) : ℕ)) : ℝ) = ((n + k + 1 : ℕ) : ℝ) := by norm_cast
    rw [h9]
    nlinarith

/-- Estimate (5), when `K r ≤ n`. -/
lemma aff_run_ge_exp {n : ℕ} (hn : S.n₀ ≤ n) {x y : Z} (hr : S.K * dist x y ≤ n) (k : ℕ) :
    ∀ {μ ν : Z →₀ ℝ}, S.IsLaw (n + k) x μ → S.IsLaw (n + k) y ν →
      aff μ ν * Real.exp (-(S.K ^ 2 * dist x y ^ 2 * ((n : ℝ)⁻¹ - ((n + k : ℕ) : ℝ)⁻¹))) ≤
        aff (S.run n x k μ) (S.run n y k ν) := by
  have hn1 : 1 ≤ n := S.one_le_n₀.trans hn
  induction k with
  | zero => intro μ ν _ _; simp [run]
  | succ k ih =>
    intro μ ν hμ hν
    have hj : S.n₀ < n + k + 1 := by omega
    have h1 := ih (IsLaw.step (j := n + k) (by omega) hμ) (IsLaw.step (j := n + k) (by omega) hν)
    have h2 := S.aff_step hj hμ hν
    have h4 := aff_nonneg μ ν
    refine le_trans ?_ h1
    have hK := S.K_nonneg
    have hc : 0 ≤ S.K ^ 2 * dist x y ^ 2 := by positivity
    have hm : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k)
    have hnm : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + k)
    have e : (((n + k + 1 : ℕ) : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have h9 : (((n + (k + 1) : ℕ)) : ℝ) = ((n + k + 1 : ℕ) : ℝ) := by norm_cast
    have hcm : S.K ^ 2 * dist x y ^ 2 ≤ (((n + k : ℕ) : ℝ) + 1) ^ 2 := by
      rw [← mul_pow]
      have : S.K * dist x y ≤ ((n + k : ℕ) : ℝ) + 1 := by linarith
      gcongr
    rw [h9]
    rw [e] at h2 ⊢
    set c := S.K ^ 2 * dist x y ^ 2
    set m := ((n + k : ℕ) : ℝ)
    set τ := c / (2 * (m + 1) ^ 2)
    have hτ0 : 0 ≤ τ := by positivity
    have hτ : τ ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : 2 * τ ≤ c * (m⁻¹ - (m + 1)⁻¹) := by
      have h6 : m⁻¹ - (m + 1)⁻¹ = 1 / (m * (m + 1)) := by field_simp; ring
      have h7 : 2 * τ = c / (m + 1) ^ 2 := by simp only [τ]; field_simp
      rw [h6, h7, mul_one_div]
      apply div_le_div_of_nonneg_left hc (by positivity)
      nlinarith
    -- `exp (-2τ) ≤ 1 - τ` for `0 ≤ τ ≤ 1/2`
    have h10 : Real.exp (-(2 * τ)) ≤ 1 - τ := by
      have h11 : 1 + 2 * τ ≤ Real.exp (2 * τ) := by linarith [Real.add_one_le_exp (2 * τ)]
      rw [Real.exp_neg]
      calc (Real.exp (2 * τ))⁻¹ ≤ (1 + 2 * τ)⁻¹ := by gcongr
        _ ≤ 1 - τ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          nlinarith
    calc aff μ ν * Real.exp (-(c * ((n : ℝ)⁻¹ - (m + 1)⁻¹)))
        ≤ aff μ ν * (Real.exp (-(2 * τ)) * Real.exp (-(c * ((n : ℝ)⁻¹ - m⁻¹)))) := by
          rw [← Real.exp_add]
          gcongr
          nlinarith
      _ ≤ aff μ ν * ((1 - τ) * Real.exp (-(c * ((n : ℝ)⁻¹ - m⁻¹)))) := by gcongr
      _ = (1 - τ) * aff μ ν * Real.exp (-(c * ((n : ℝ)⁻¹ - m⁻¹))) := by ring
      _ ≤ _ := by gcongr

/-- Starting at a higher eligible level does not change the law. -/
lemma run_single_eq {n : ℕ} (hn : S.n₀ ≤ n) {x o : Z} {k : ℕ} (hx : S.a x o ≤ (n + k : ℕ))
    (hd : S.H * dist x o ≤ (n + k : ℕ)) (l : ℕ) :
    S.run n x (k + l) (Finsupp.single o 1) = S.run n x k (Finsupp.single o 1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hle : ((n + k : ℕ) : ℝ) ≤ ((n + (k + l) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + k ≤ n + (k + l) + 1)
    have h1 : S.step (n + (k + l) + 1) x (Finsupp.single o 1) = Finsupp.single o 1 := by
      refine S.step_single (by omega) (hx.trans hle) ?_
      rw [le_div_iff₀ S.H_pos]; linarith
    calc S.run n x (k + (l + 1)) (Finsupp.single o 1)
        = S.run n x (k + l) (S.step (n + (k + l) + 1) x (Finsupp.single o 1)) := rfl
      _ = _ := by rw [h1, ih]

/-- The laws of Section 2.3 with their affinity estimates. -/
theorem exists_laws (o : Z) {n : ℕ} (hn : S.n₀ ≤ n) :
    ∃ μ : Z → Z →₀ ℝ, (∀ x, S.IsLaw n x (μ x)) ∧ ∀ x y,
      1 - S.K ^ 2 * dist x y ^ 2 / (2 * n) ≤ aff (μ x) (μ y) ∧
      (S.K * dist x y ≤ n → Real.exp (-S.K ^ 2 * dist x y ^ 2 / n) ≤ aff (μ x) (μ y)) := by
  classical
  have hn1 : 1 ≤ n := S.one_le_n₀.trans hn
  let k : Z → ℕ := fun x => ⌈max (S.a x o) (S.H * dist x o)⌉₊
  have hk : ∀ x l, S.a x o ≤ (n + (k x + l) : ℕ) ∧ S.H * dist x o ≤ (n + (k x + l) : ℕ) := by
    intro x l
    have h1 : max (S.a x o) (S.H * dist x o) ≤ (k x : ℝ) := Nat.le_ceil _
    have h2 : (k x : ℝ) ≤ (n + (k x + l) : ℕ) := by exact_mod_cast (by omega)
    exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩
  let δ : Z →₀ ℝ := Finsupp.single o 1
  have hrun : ∀ x l, S.run n x (k x + l) δ = S.run n x (k x) δ := fun x l =>
    S.run_single_eq hn (by simpa using (hk x 0).1) (by simpa using (hk x 0).2) l
  have hδ : aff δ δ = 1 := by
    simp only [aff, δ]
    rw [Finsupp.support_single _ one_ne_zero]; simp
  refine ⟨fun x => S.run n x (k x) δ, fun x => S.isLaw_run hn _
    (IsLaw.single S (by simpa using (hk x 0).1)), fun x y => ?_⟩
  -- a common eligible level
  have hx : S.IsLaw (n + (k x + k y)) x δ := IsLaw.single S (hk x (k y)).1
  have hy : S.IsLaw (n + (k x + k y)) y δ := IsLaw.single S (by
    have := (hk y (k x)).1; rwa [add_comm (k y)] at this)
  have ex : S.run n x (k x) δ = S.run n x (k x + k y) δ := (hrun x (k y)).symm
  have ey : S.run n y (k y) δ = S.run n y (k x + k y) δ := by
    rw [add_comm (k x)]; exact (hrun y (k x)).symm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hinv : (0 : ℝ) ≤ (((n + (k x + k y) : ℕ)) : ℝ)⁻¹ := by positivity
  have hc : 0 ≤ S.K ^ 2 * dist x y ^ 2 := by positivity
  dsimp only
  rw [ex, ey]
  constructor
  · have h := S.aff_run_ge hn (k x + k y) hx hy
    rw [hδ] at h
    refine le_trans ?_ h
    have : S.K ^ 2 * dist x y ^ 2 / (2 * n) = S.K ^ 2 * dist x y ^ 2 / 2 * (n : ℝ)⁻¹ := by
      field_simp
    rw [this]
    nlinarith
  · intro hr
    have h := S.aff_run_ge_exp hn hr (k x + k y) hx hy
    rw [hδ, one_mul] at h
    refine le_trans (Real.exp_le_exp.2 ?_) h
    have : -S.K ^ 2 * dist x y ^ 2 / n = -(S.K ^ 2 * dist x y ^ 2 * (n : ℝ)⁻¹) := by
      field_simp
    rw [this]
    nlinarith

end DescentSystem

end PropA
