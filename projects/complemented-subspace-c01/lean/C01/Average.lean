import Challenge
set_option linter.all false

/-! # Time averages of a contraction semigroup -/

open Filter Topology Set MeasureTheory intervalIntegral
open scoped NNReal

noncomputable section

namespace C01

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  {A : ℝ≥0 → B →L[𝕜] B}

section basic
variable (hA : IsContractionSemigroup A)
include hA

lemma orbit_continuous (x : B) : Continuous fun s : ℝ => A s.toNNReal x :=
  (hA.continuous x).comp continuous_real_toNNReal

lemma norm_orbit_le (s : ℝ≥0) (x : B) : ‖A s x‖ ≤ ‖x‖ := by
  simpa using (A s).le_of_opNorm_le (hA.norm_le s) x

lemma semigroup_comm (s t : ℝ≥0) (x : B) : A s (A t x) = A t (A s x) := by
  rw [← ContinuousLinearMap.comp_apply, ← hA.add, add_comm, hA.add]; rfl

lemma semigroup_add (s t : ℝ≥0) (x : B) : A (s + t) x = A s (A t x) := by rw [hA.add]; rfl

end basic

variable [CompleteSpace B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]

/-- `∫_0^t A_s x ds`. -/
def cumul (A : ℝ≥0 → B →L[𝕜] B) (hA : IsContractionSemigroup A) (t : ℝ≥0) : B →L[𝕜] B :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ s in (0 : ℝ)..t, A s.toNNReal x
      map_add' := fun x y => by
        rw [← integral_add ((orbit_continuous hA x).intervalIntegrable _ _)
          ((orbit_continuous hA y).intervalIntegrable _ _)]
        simp only [map_add]
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        simp only [map_smul] } t
    fun x => by
      have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := ‖x‖)
        (f := fun s => A s.toNNReal x) fun s _ => norm_orbit_le hA _ x
      rw [sub_zero, NNReal.abs_eq, mul_comm] at this
      exact this

variable (hA : IsContractionSemigroup A)

lemma cumul_apply (t : ℝ≥0) (x : B) : cumul A hA t x = ∫ s in (0 : ℝ)..t, A s.toNNReal x := rfl

lemma norm_cumul_le (t : ℝ≥0) : ‖cumul A hA t‖ ≤ t := LinearMap.mkContinuous_norm_le _ t.2 _

/-- A bounded operator that commutes with the semigroup commutes with its integral. -/
lemma comp_cumul (S : B →L[𝕜] B) (hS : ∀ s x, S (A s x) = A s (S x)) (t : ℝ≥0) (x : B) :
    S (cumul A hA t x) = cumul A hA t (S x) := by
  have := (S.restrictScalars ℝ).intervalIntegral_comp_comm (μ := volume) (a := 0) (b := t)
    ((orbit_continuous hA x).intervalIntegrable _ _)
  rw [cumul_apply, cumul_apply]
  refine this.symm.trans ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', hS]

lemma cumul_semigroup (t r : ℝ≥0) (x : B) : cumul A hA t (A r x) = ∫ s in (r : ℝ)..(r + t), A s.toNNReal x := by
  rw [cumul_apply]
  have h1 := integral_comp_add_left (a := 0) (b := t) (fun s => A s.toNNReal x) (r : ℝ)
  rw [add_zero] at h1
  rw [← h1]
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  have h2 : ((r : ℝ) + s).toNNReal = s.toNNReal + r := by
    rw [Real.toNNReal_add r.coe_nonneg hs.1, Real.toNNReal_coe, add_comm]
  rw [h2, semigroup_add hA]

lemma cumul_add (t r : ℝ≥0) (x : B) : cumul A hA (r + t) x = cumul A hA r x + cumul A hA t (A r x) := by
  rw [cumul_semigroup, cumul_apply, cumul_apply, NNReal.coe_add,
    integral_add_adjacent_intervals ((orbit_continuous hA x).intervalIntegrable _ _)
      ((orbit_continuous hA x).intervalIntegrable _ _)]

/-- The two integrals cancel on the overlap. -/
lemma cumul_sub_comm (t r : ℝ≥0) (x : B) :
    cumul A hA t (x - A r x) = cumul A hA r (x - A t x) := by
  have h1 := cumul_add hA t r x
  have h2 := cumul_add hA r t x
  rw [add_comm] at h2
  rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← h2, h1]

/-- `T_j` as an operator. -/
def avgOp (j : ℤ) : B →L[𝕜] B := (((2 : ℝ) ^ j)⁻¹ : 𝕜) • cumul A hA ((2 : ℝ≥0) ^ j)

lemma real_smul_eq (r : ℝ) (x : B) : r • x = (r : 𝕜) • x := (RCLike.real_smul_eq_coe_smul (K := 𝕜) r x)

lemma avgOp_apply (j : ℤ) (x : B) : avgOp hA j x = timeAverage A j x := by
  rw [avgOp, timeAverage, ContinuousLinearMap.smul_apply, cumul_apply, real_smul_eq (𝕜 := 𝕜)]
  push_cast; rfl

/-- `H_j` as an operator. -/
def halfOp (A : ℝ≥0 → B →L[𝕜] B) (j : ℤ) : B →L[𝕜] B :=
  (2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 B - A ((2 : ℝ≥0) ^ j))

lemma halfOp_apply (j : ℤ) (x : B) : halfOp A j x = halfDifference A j x := by
  rw [halfOp, halfDifference, real_smul_eq (𝕜 := 𝕜)]; push_cast; rfl

lemma norm_two_zpow (j : ℤ) : ‖(((2 : ℝ) ^ j)⁻¹ : 𝕜)‖ = ((2 : ℝ) ^ j)⁻¹ := by
  rw [norm_inv, norm_zpow]; simp

lemma norm_avgOp_le (j : ℤ) : ‖avgOp hA j‖ ≤ 1 := by
  rw [avgOp, norm_smul, norm_two_zpow, inv_mul_le_iff₀ (by positivity), mul_one]
  simpa using norm_cumul_le hA ((2 : ℝ≥0) ^ j)

include hA in
lemma norm_halfOp_le (j : ℤ) : ‖halfOp A j‖ ≤ 1 := by
  rw [halfOp, norm_smul, norm_inv]
  have h1 : ‖ContinuousLinearMap.id 𝕜 B - A ((2 : ℝ≥0) ^ j)‖ ≤ 1 + 1 :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hA.norm_le _))
  have h2 : ‖(2 : 𝕜)‖ = 2 := by simp
  rw [h2, inv_mul_le_iff₀ (by norm_num)]; linarith

/-- (row): the bound `t_k / t_j`. -/
lemma norm_avg_half_le (j k : ℤ) (x : B) : ‖avgOp hA j (halfOp A k x)‖ ≤ (2 : ℝ) ^ (k - j) * ‖x‖ := by
  have h1 : avgOp hA j (halfOp A k x) =
      (((2 : ℝ) ^ j)⁻¹ : 𝕜) • (2 : 𝕜)⁻¹ • cumul A hA ((2 : ℝ≥0) ^ k) (x - A ((2 : ℝ≥0) ^ j) x) := by
    rw [avgOp, halfOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
    congr 2
    exact cumul_sub_comm hA _ _ x
  have h2 : ‖cumul A hA ((2 : ℝ≥0) ^ k) (x - A ((2 : ℝ≥0) ^ j) x)‖ ≤ (2 : ℝ) ^ k * (2 * ‖x‖) := by
    refine ((cumul A hA _).le_of_opNorm_le (norm_cumul_le hA _) _).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [norm_orbit_le hA ((2 : ℝ≥0) ^ j) x])
  have h3 : ‖(2 : 𝕜)⁻¹‖ = 2⁻¹ := by simp
  rw [h1, norm_smul, norm_smul, norm_two_zpow, h3, zpow_sub₀ (by norm_num), inv_mul_eq_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- (split): `T_j H_j = T_j - T_{j+1}`. -/
lemma avg_half_self (j : ℤ) (x : B) : avgOp hA j (halfOp A j x) = avgOp hA j x - avgOp hA (j + 1) x := by
  have h0 : (2 : ℝ≥0) ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have h1 : ((2 : ℝ) ^ (j + 1) : 𝕜) = 2 * (2 : ℝ) ^ j := by rw [zpow_add₀ (by simp), zpow_one, mul_comm, RCLike.ofReal_ofNat]
  simp only [avgOp, halfOp, ContinuousLinearMap.smul_apply, map_smul]
  rw [h0, cumul_add, h1, ContinuousLinearMap.sub_apply, map_sub, ContinuousLinearMap.id_apply, mul_inv]
  module

lemma avgOp_semigroup (j : ℤ) (s : ℝ≥0) (x : B) : A s (avgOp hA j x) = avgOp hA j (A s x) := by
  rw [avgOp, ContinuousLinearMap.smul_apply, map_smul,
    comp_cumul hA (A s) (fun r x => semigroup_comm hA s r x), ContinuousLinearMap.smul_apply]

lemma avgOp_comm (j k : ℤ) (x : B) : avgOp hA k (avgOp hA j x) = avgOp hA j (avgOp hA k x) := by
  conv_lhs => rw [avgOp.eq_1 hA j]
  rw [ContinuousLinearMap.smul_apply, map_smul,
    comp_cumul hA (avgOp hA k) (fun r x => (avgOp_semigroup hA k r x).symm), avgOp.eq_1 hA j, ContinuousLinearMap.smul_apply]

lemma avg_half_comm (j k : ℤ) (x : B) : avgOp hA j (halfOp A k x) = halfOp A k (avgOp hA j x) := by
  simp only [halfOp, ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.sub_apply, map_sub,
    ContinuousLinearMap.id_apply, avgOp_semigroup]

/-- `T_{-n} x → x`. -/
lemma tendsto_avgOp_neg (x : B) : Tendsto (fun n : ℕ => avgOp hA (-n : ℤ) x) atTop (𝓝 x) := by
  have hd : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, A s.toNNReal x) (A (0 : ℝ).toNNReal x) 0 :=
    integral_hasDerivAt_right (by simp) ((orbit_continuous hA x).stronglyMeasurableAtFilter _ _)
      (orbit_continuous hA x).continuousAt
  have h1 := hd.tendsto_slope_zero
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-n : ℤ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by simp⟩
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    refine this.congr fun n => by simp
  have h3 := h1.comp h2
  simp only [Real.toNNReal_zero, hA.zero, ContinuousLinearMap.id_apply] at h3
  refine h3.congr fun n => ?_
  rw [avgOp_apply, timeAverage]; simp

end C01
