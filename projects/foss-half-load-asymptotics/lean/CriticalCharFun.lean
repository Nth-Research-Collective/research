import CriticalQueueBand
import CriticalMomentsStable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Characteristic Function Convergence and Dyadic Weak Limit (`paper/critical.tex`, Subsection 2.3)

Proves:
1. Complex exponential Taylor bounds (`norm_exp_I_sub_one_le`, `norm_exp_I_sub_one_sub_I_le`,
   `norm_exp_I_sub_quadratic_le`), telescoping power limit (`tendsto_pow_of_mul_sub_one`),
   and complex product expectation for independent bounded random variables.
2. One-dimensional characteristic-function convergence `T(x) * (φ_{X/x}(u) - 1) → ψ_α(u)`
   for both `α ≥ 2` (using `V_slowly_varying` and `V_x_sq_F_littleO`) and `1 < α < 2`
   (via Fubini layer-cake representation, uniform Potter majorant, dominated convergence,
   and integration by parts).
3. Scaling of `characteristicExponent` (`characteristicExponent_scale`) and joint weak
   convergence of the `2^m` dyadic block sums and their prefix maximum via Mathlib's
   Lévy continuity theorem (`ProbabilityMeasure.tendsto_of_tendsto_charFun`) and continuous
   mapping (`ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous`).
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section ComplexCharFunHelpers

lemma hasDerivAt_exp_ofReal_mul_I (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((c * s : ℝ) : ℂ) * Complex.I))
      (((c : ℂ) * Complex.I) * Complex.exp (((c * t : ℝ) : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (((c * s : ℝ) : ℂ) * Complex.I)) (((c : ℂ) * Complex.I)) t := by
    have ha : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hb := ha.const_mul (c : ℂ)
    have hc := hb.mul_const Complex.I
    have heq : (fun s : ℝ => (c : ℂ) * (s : ℂ) * Complex.I) =
        fun s : ℝ => (((c * s : ℝ) : ℂ) * Complex.I) := by
      ext s; push_cast; ring
    rw [heq] at hc
    simpa using hc
  simpa [mul_comm] using h1.cexp

lemma norm_exp_I_sub_one_le (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ≤ min 2 |y| := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((y : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  · have hftc : Complex.exp ((y : ℂ) * Complex.I) - 1 =
        ∫ t in (0 : ℝ)..y, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t _ => by
        simpa using hasDerivAt_exp_ofReal_mul_I 1 t
      have hint : IntervalIntegrable (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I)) volume 0 y :=
        (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).intervalIntegrable _ _
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simpa using h.symm
    rw [hftc]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
      (C := (1 : ℝ)) (f := fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))
      fun t _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa [sub_zero] using hbd

lemma norm_exp_I_sub_one_sub_I_le (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I‖ ≤ min (2 + |y|) (y ^ 2 / 2) := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I‖
        ≤ ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ + ‖(y : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ 2 + |y| := by
          have h1 := (norm_exp_I_sub_one_le y).trans (min_le_left _ _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          linarith
  · have hftc : Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I =
        ∫ t in (0 : ℝ)..y, Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I)
            (Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
          simpa using hasDerivAt_exp_ofReal_mul_I 1 t
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        have h3 := (h1.sub (hasDerivAt_const t (1 : ℂ))).sub h2
        exact h3.congr_deriv (by ring)
      have hint : IntervalIntegrable
          (fun t : ℝ => Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)) volume 0 y :=
        (continuous_const.mul (((Complex.continuous_ofReal.mul continuous_const).cexp).sub
          continuous_const)).intervalIntegrable _ _
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simpa using h.symm
    rw [hftc]
    by_cases hy : 0 ≤ y
    · have hbd : ‖∫ t in (0 : ℝ)..y, Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)‖ ≤
          ∫ t in (0 : ℝ)..y, t := by
        refine intervalIntegral.norm_integral_le_of_norm_le hy ?_
          (continuous_id.intervalIntegrable _ _)
        refine ae_of_all _ fun t ht => ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖
            ≤ |t| := (norm_exp_I_sub_one_le t).trans (min_le_right _ _)
          _ = t := abs_of_pos ht.1
      have hint_id : ∫ t in (0 : ℝ)..y, t = y ^ 2 / 2 := by
        rw [integral_id, zero_pow (by norm_num), sub_zero]
      exact hbd.trans_eq hint_id
    · push Not at hy
      rw [intervalIntegral.integral_symm, norm_neg]
      have hbd : ‖∫ t in y..(0 : ℝ), Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)‖ ≤
          ∫ t in y..(0 : ℝ), (-t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hy.le ?_
          (continuous_neg.intervalIntegrable _ _)
        refine ae_of_all _ fun t ht => ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖
            ≤ |t| := (norm_exp_I_sub_one_le t).trans (min_le_right _ _)
          _ = -t := abs_of_nonpos ht.2
      have hint_neg : ∫ t in y..(0 : ℝ), (-t) = y ^ 2 / 2 := by
        rw [intervalIntegral.integral_neg, integral_id, zero_pow (by norm_num), zero_sub]; ring
      exact hbd.trans_eq hint_neg

lemma norm_exp_I_sub_quadratic_le (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + ((y ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      |y| ^ 3 / 6 := by
  have hftc : Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + ((y ^ 2 / 2 : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..y, Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I +
            ((s ^ 2 / 2 : ℝ) : ℂ))
          (Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        simpa using hasDerivAt_exp_ofReal_mul_I 1 t
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      have h3 : HasDerivAt (fun s : ℝ => ((s ^ 2 / 2 : ℝ) : ℂ)) (t : ℂ) t := by
        have hr : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          simpa using this
        simpa using hr.ofReal_comp
      have h4 := ((h1.sub (hasDerivAt_const t (1 : ℂ))).sub h2).add h3
      refine h4.congr_deriv ?_
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * Complex.exp ((t : ℂ) * Complex.I) - 0 - Complex.I + (t : ℂ)
          = Complex.I * Complex.exp ((t : ℂ) * Complex.I) - Complex.I - (t : ℂ) * (-1) := by ring
        _ = Complex.I * Complex.exp ((t : ℂ) * Complex.I) - Complex.I - (t : ℂ) * (Complex.I * Complex.I) := by rw [hI2]
        _ = Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I) := by ring
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)) volume 0 y :=
      (continuous_const.mul ((((Complex.continuous_ofReal.mul continuous_const).cexp).sub
        continuous_const).sub (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using h.symm
  rw [hftc]
  by_cases hy : 0 ≤ y
  · have hbd : ‖∫ t in (0 : ℝ)..y, Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)‖ ≤
        ∫ t in (0 : ℝ)..y, t ^ 2 / 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hy ?_
        (((continuous_pow 2).div_const 2).intervalIntegrable _ _)
      refine ae_of_all _ fun t _ => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_exp_I_sub_one_sub_I_le t).trans (min_le_right _ _)
    have hint_sq : ∫ t in (0 : ℝ)..y, t ^ 2 / 2 = |y| ^ 3 / 6 := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (by norm_num), sub_zero, abs_of_nonneg hy]
      norm_num; ring
    exact hbd.trans_eq hint_sq
  · push Not at hy
    rw [intervalIntegral.integral_symm, norm_neg]
    have hbd : ‖∫ t in y..(0 : ℝ), Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)‖ ≤
        ∫ t in y..(0 : ℝ), t ^ 2 / 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hy.le ?_
        (((continuous_pow 2).div_const 2).intervalIntegrable _ _)
      refine ae_of_all _ fun t _ => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_exp_I_sub_one_sub_I_le t).trans (min_le_right _ _)
    have hint_sq : ∫ t in y..(0 : ℝ), t ^ 2 / 2 = |y| ^ 3 / 6 := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (by norm_num), zero_sub, abs_of_neg hy]
      norm_num; ring
    exact hbd.trans_eq hint_sq

lemma norm_pow_sub_pow_le_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hsplit : a ^ (r + 1) - b ^ (r + 1) = a * (a ^ r - b ^ r) + (a - b) * b ^ r := by ring
    rw [hsplit]
    calc ‖a * (a ^ r - b ^ r) + (a - b) * b ^ r‖
        ≤ ‖a * (a ^ r - b ^ r)‖ + ‖(a - b) * b ^ r‖ := norm_add_le _ _
      _ = ‖a‖ * ‖a ^ r - b ^ r‖ + ‖a - b‖ * ‖b‖ ^ r := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((r : ℝ) * ‖a - b‖) + ‖a - b‖ * 1 ^ r := by
          refine add_le_add (mul_le_mul ha ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb r) (norm_nonneg _))
      _ = ((r + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- Telescoping exponential limit for complex numbers in the closed unit disk:
    if `‖z i‖ ≤ 1`, `m i * (z i - 1) → w`, and `z i → 1`, then `(z i) ^ (m i) → exp w`. -/
lemma tendsto_pow_of_mul_sub_one {m : ℕ → ℕ} {z : ℕ → ℂ} {w : ℂ}
    (hnorm : ∀ i, ‖z i‖ ≤ 1)
    (hmul : Tendsto (fun i => (m i : ℂ) * (z i - 1)) atTop (𝓝 w))
    (hz : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun i => (z i) ^ (m i)) atTop (𝓝 (Complex.exp w)) := by
  have hexp_lim : Tendsto (fun i => Complex.exp ((m i : ℂ) * (z i - 1))) atTop (𝓝 (Complex.exp w)) :=
    (Complex.continuous_exp.tendsto w).comp hmul
  have hdiff_lim : Tendsto (fun i => (z i) ^ (m i) - Complex.exp ((m i : ℂ) * (z i - 1))) atTop (𝓝 0) := by
    have hnorm_sub : Tendsto (fun i => ‖z i - 1‖) atTop (𝓝 0) := by
      have h1 := (hz.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
      simpa using h1
    have hmul_norm : Tendsto (fun i => (m i : ℝ) * ‖z i - 1‖) atTop (𝓝 ‖w‖) := by
      have h1 := hmul.norm
      simpa only [norm_mul, Complex.norm_natCast] using h1
    have hprod_lim : Tendsto (fun i => ((m i : ℝ) * ‖z i - 1‖) * ‖z i - 1‖) atTop (𝓝 0) := by
      simpa using hmul_norm.mul hnorm_sub
    refine squeeze_zero_norm' ?_ hprod_lim
    filter_upwards [hnorm_sub.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1))] with i hi
    have hre : (z i - 1).re ≤ 0 := by
      have h1 : (z i).re ≤ ‖z i‖ := Complex.re_le_norm (z i)
      simp only [Complex.sub_re, Complex.one_re]
      linarith [hnorm i]
    have hexp_norm : ‖Complex.exp (z i - 1)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hre
    have hpow_eq : Complex.exp ((m i : ℂ) * (z i - 1)) = (Complex.exp (z i - 1)) ^ (m i) := by
      rw [← Complex.exp_nat_mul]
    rw [hpow_eq]
    have hstep := norm_pow_sub_pow_le_of_norm_le_one (hnorm i) hexp_norm (m i)
    have hrem : ‖z i - Complex.exp (z i - 1)‖ ≤ ‖z i - 1‖ ^ 2 := by
      have heq : z i - Complex.exp (z i - 1) = -(Complex.exp (z i - 1) - (1 + (z i - 1))) := by ring
      rw [heq, norm_neg]
      have hbd := Complex.exp_bound (x := z i - 1) hi.le (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at hbd
      have hconst : ((Nat.succ 2 : ℝ) * ((Nat.factorial 2 : ℝ) * 2)⁻¹) ≤ 1 := by norm_num
      calc ‖Complex.exp (z i - 1) - (1 + (z i - 1))‖
          ≤ ‖z i - 1‖ ^ 2 * ((Nat.succ 2 : ℝ) * ((Nat.factorial 2 : ℝ) * 2)⁻¹) := hbd
        _ ≤ ‖z i - 1‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hconst (sq_nonneg _)
        _ = ‖z i - 1‖ ^ 2 := mul_one _
    calc ‖(z i) ^ (m i) - (Complex.exp (z i - 1)) ^ (m i)‖
        ≤ (m i : ℝ) * ‖z i - Complex.exp (z i - 1)‖ := hstep
      _ ≤ (m i : ℝ) * ‖z i - 1‖ ^ 2 := mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg _)
      _ = ((m i : ℝ) * ‖z i - 1‖) * ‖z i - 1‖ := by ring
  have hsum := hdiff_lim.add hexp_lim
  simpa using hsum

/-- Expectation of a finite product of independent bounded measurable complex random variables. -/
lemma iIndepFun_integral_finset_prod_complex {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] {f : ι → Ω → ℂ}
    (hind : iIndepFun f μ) (hmeas : ∀ i, Measurable (f i)) (_hbd : ∀ i ω, ‖f i ω‖ ≤ 1)
    (s : Finset ι) :
    ∫ ω, (∏ i ∈ s, f i ω) ∂μ = ∏ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hind_pair := hind.indepFun_finset {a} s hdisj hmeas
    let g₁ : (({a} : Finset ι) → ℂ) → ℂ := fun v => v ⟨a, Finset.mem_singleton_self a⟩
    let g₂ : (s → ℂ) → ℂ := fun v => ∏ i : s, v i
    have hg₁ : Measurable g₁ := measurable_pi_apply _
    have hg₂ : Measurable g₂ := Finset.measurable_prod _ fun i _ => measurable_pi_apply i
    have hind_f : IndepFun (f a) (fun ω => ∏ i ∈ s, f i ω) μ := by
      have hcomp := hind_pair.comp hg₁ hg₂
      have heq1 : g₁ ∘ (fun ω (i : ({a} : Finset ι)) => f i.1 ω) = f a := rfl
      have heq2 : g₂ ∘ (fun ω (i : s) => f i.1 ω) = fun ω => ∏ i ∈ s, f i ω := by
        ext ω; dsimp only [Function.comp_def, g₂]; exact Finset.prod_coe_sort s (fun i => f i ω)
      rwa [heq1, heq2] at hcomp
    have hmul := hind_f.integral_mul_eq_mul_integral (hmeas a).aestronglyMeasurable
      (Finset.measurable_prod s fun i _ => hmeas i).aestronglyMeasurable
    change ∫ ω, (f a * fun ω => ∏ i ∈ s, f i ω) ω ∂μ = _
    rw [hmul, ih]

end ComplexCharFunHelpers

section OneDimCharFunLimit

/-- Tail integral bound for `|X_0| * 1_{|X_0| > x}`: `O(x * F(x))` for `α > 1`. -/
lemma net_abs_tail_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x in atTop,
      ∫ ω, Set.indicator {ω | x < |netInc k A B 0 ω|} (fun ω => |netInc k A B 0 ω|) ω ∂μ ≤
        C * x * tail μ (B 0) x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C_B, hC_B, hev_Bex⟩ := service_excess_mean_le hα (hQ.measurableB 0) hQ.integrableB hF
  have hA_le_B : ∀ᶠ y in atTop, tail μ (A 0) y ≤ tail μ (B 0) y := by
    filter_upwards [hlight.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1)),
      regularServiceTail_pos hF] with y hy hFy
    exact ((div_lt_one hFy).mp hy).le
  rcases eventually_atTop.mp hA_le_B with ⟨y₀, hy₀⟩
  have hBex_divk : ∀ᶠ x in atTop,
      ∫ ω, max 0 (B 0 ω - x / (k : ℝ)) ∂μ ≤ C_B * (x / (k : ℝ)) * tail μ (B 0) (x / (k : ℝ)) :=
    (tendsto_id.atTop_div_const hk_pos).eventually hev_Bex
  have hrat_divk : ∀ᶠ x in atTop,
      tail μ (B 0) (x / (k : ℝ)) ≤ (((k : ℝ)⁻¹) ^ (-α) + 1) * tail μ (B 0) x := by
    have h1 := (regularServiceTail_ratio hF (inv_pos.mpr hk_pos)).eventually
      (gt_mem_nhds (lt_add_one (((k : ℝ)⁻¹) ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    have hmul : (k : ℝ)⁻¹ * x = x / (k : ℝ) := by ring
    rw [hmul] at hx
    exact ((div_lt_iff₀ hFx).mp hx).le
  have hnet_tail : ∀ᶠ x in atTop, μ.real {ω | x < |netInc k A B 0 ω|} ≤ 2 * tail μ (B 0) x := by
    have h1 := (net_abs_tail_equiv hk hα hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    exact ((div_lt_iff₀ hFx).mp hx).le
  set C : ℝ := 2 + C_B + C_B * (((k : ℝ)⁻¹) ^ (-α) + 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev_Bex, hBex_divk, hrat_divk, hnet_tail,
    eventually_ge_atTop (max 1 ((k : ℝ) * max 0 y₀)), regularServiceTail_pos hF]
    with x hBex hBex_k hFk hnt hx_ge hFx
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx_ge)
  have hxk_ge : y₀ ≤ x / (k : ℝ) := by
    have h1 : (k : ℝ) * max 0 y₀ ≤ x := (le_max_right _ _).trans hx_ge
    have h2 : max 0 y₀ ≤ x / (k : ℝ) := (le_div_iff₀' hk_pos).mpr h1
    exact (le_max_right 0 y₀).trans h2
  have hX_meas : Measurable (netInc k A B 0) := measurable_netInc hQ.measurableA hQ.measurableB 0
  have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hset_m : MeasurableSet {ω | x < |netInc k A B 0 ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX_meas)
  have hBex_int : Integrable (fun ω => max 0 (B 0 ω - x)) μ := by
    refine hQ.integrableB.norm.mono'
      (measurable_const.max ((hQ.measurableB 0).sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (by linarith [le_abs_self (B 0 ω)])
  have hAex_int : Integrable (fun ω => max 0 ((k : ℝ) * A 0 ω - x)) μ := by
    refine (hQ.integrableA.const_mul (k : ℝ)).norm.mono'
      (measurable_const.max ((measurable_const.mul (hQ.measurableA 0)).sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (by linarith [le_abs_self ((k : ℝ) * A 0 ω)])
  have hAex_bd : ∫ ω, max 0 ((k : ℝ) * A 0 ω - x) ∂μ ≤ (k : ℝ) * ∫ ω, max 0 (B 0 ω - x / (k : ℝ)) ∂μ := by
    have hpt : ∀ ω, max 0 ((k : ℝ) * A 0 ω - x) = (k : ℝ) * max 0 (A 0 ω - x / (k : ℝ)) := fun ω => by
      rw [mul_max_of_nonneg _ _ hk_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hk_pos.ne']
    simp_rw [hpt, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
    have hZ0_m : Measurable (fun ω => max 0 (A 0 ω - x / (k : ℝ))) :=
      measurable_const.max ((hQ.measurableA 0).sub measurable_const)
    have hZ2_m : Measurable (fun ω => max 0 (B 0 ω - x / (k : ℝ))) :=
      measurable_const.max ((hQ.measurableB 0).sub measurable_const)
    have hZ0_int : Integrable (fun ω => max 0 (A 0 ω - x / (k : ℝ))) μ := by
      refine hQ.integrableA.norm.mono' hZ0_m.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (by linarith [le_abs_self (A 0 ω), div_pos hx_pos hk_pos])
    have hZ2_int : Integrable (fun ω => max 0 (B 0 ω - x / (k : ℝ))) μ := by
      refine hQ.integrableB.norm.mono' hZ2_m.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (by linarith [le_abs_self (B 0 ω), div_pos hx_pos hk_pos])
    have hle_lint : (∫⁻ ω, ENNReal.ofReal (max 0 (A 0 ω - x / (k : ℝ))) ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (max 0 (B 0 ω - x / (k : ℝ))) ∂μ := by
      rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ => le_max_left 0 _) hZ0_m.aemeasurable,
          lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ => le_max_left 0 _) hZ2_m.aemeasurable]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hsetA : {ω | t < max 0 (A 0 ω - x / (k : ℝ))} = {ω | x / (k : ℝ) + t < A 0 ω} := by
        ext ω; simp only [Set.mem_setOf_eq, lt_max_iff]
        exact ⟨fun h => h.elim (fun h0 => by linarith) (fun h1 => by linarith), fun h1 => Or.inr (by linarith)⟩
      have hsetB : {ω | t < max 0 (B 0 ω - x / (k : ℝ))} = {ω | x / (k : ℝ) + t < B 0 ω} := by
        ext ω; simp only [Set.mem_setOf_eq, lt_max_iff]
        exact ⟨fun h => h.elim (fun h0 => by linarith) (fun h1 => by linarith), fun h1 => Or.inr (by linarith)⟩
      rw [hsetA, hsetB]
      have hy : y₀ ≤ x / (k : ℝ) + t := by linarith
      have hAB := hy₀ (x / (k : ℝ) + t) hy
      unfold tail at hAB
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | x / (k : ℝ) + t < A 0 ω}),
          ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | x / (k : ℝ) + t < B 0 ω})]
      exact ENNReal.ofReal_le_ofReal hAB
    have h1 := ofReal_integral_eq_lintegral_ofReal hZ0_int (ae_of_all _ fun _ => le_max_left 0 _)
    have h2 := ofReal_integral_eq_lintegral_ofReal hZ2_int (ae_of_all _ fun _ => le_max_left 0 _)
    have h3 : ENNReal.ofReal (∫ ω, max 0 (A 0 ω - x / (k : ℝ)) ∂μ) ≤
        ENNReal.ofReal (∫ ω, max 0 (B 0 ω - x / (k : ℝ)) ∂μ) := by rw [h1, h2]; exact hle_lint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => le_max_left 0 _)).mp h3
  have hind_int : Integrable (Set.indicator {ω | x < |netInc k A B 0 ω|} (fun _ => x)) μ :=
    (integrable_const x).indicator hset_m
  have hBA_int : Integrable (fun ω => max 0 (B 0 ω - x) + max 0 ((k : ℝ) * A 0 ω - x)) μ :=
    hBex_int.add hAex_int
  have hmono : ∫ ω, Set.indicator {ω | x < |netInc k A B 0 ω|} (fun ω => |netInc k A B 0 ω|) ω ∂μ ≤
      ∫ ω, (Set.indicator {ω | x < |netInc k A B 0 ω|} (fun _ => x) ω +
        (max 0 (B 0 ω - x) + max 0 ((k : ℝ) * A 0 ω - x))) ∂μ := by
    refine integral_mono_ae (hX_int.abs.indicator hset_m) (hind_int.add hBA_int) ?_
    filter_upwards [hQ.nonnegativeA 0, hQ.nonnegativeB 0] with ω hA0 hB0
    by_cases hgt : x < |netInc k A B 0 ω|
    · have hmem : ω ∈ {ω | x < |netInc k A B 0 ω|} := hgt
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      have habs_le : |netInc k A B 0 ω| ≤ max (B 0 ω) ((k : ℝ) * A 0 ω) := by
        unfold netInc
        have hkA : 0 ≤ (k : ℝ) * A 0 ω := mul_nonneg hk_pos.le hA0
        rw [abs_le]
        exact ⟨by linarith [le_max_right (B 0 ω) ((k : ℝ) * A 0 ω)],
               by linarith [le_max_left (B 0 ω) ((k : ℝ) * A 0 ω)]⟩
      have hmax_sub : max (B 0 ω) ((k : ℝ) * A 0 ω) - x ≤
          max 0 (B 0 ω - x) + max 0 ((k : ℝ) * A 0 ω - x) := by
        rcases le_total (B 0 ω) ((k : ℝ) * A 0 ω) with hle | hle
        · rw [max_eq_right hle]
          linarith [le_max_left (0 : ℝ) (B 0 ω - x), le_max_right (0 : ℝ) ((k : ℝ) * A 0 ω - x)]
        · rw [max_eq_left hle]
          linarith [le_max_right (0 : ℝ) (B 0 ω - x), le_max_left (0 : ℝ) ((k : ℝ) * A 0 ω - x)]
      linarith
    · have hnot : ω ∉ {ω | x < |netInc k A B 0 ω|} := hgt
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, zero_add]
      exact add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  rw [integral_add hind_int hBA_int, integral_add hBex_int hAex_int,
    integral_indicator_const x hset_m, smul_eq_mul, mul_comm] at hmono
  have hAex_final : ∫ ω, max 0 ((k : ℝ) * A 0 ω - x) ∂μ ≤
      C_B * (((k : ℝ)⁻¹) ^ (-α) + 1) * x * tail μ (B 0) x := by
    have h1 : (k : ℝ) * (C_B * (x / (k : ℝ)) * tail μ (B 0) (x / (k : ℝ))) =
        C_B * x * tail μ (B 0) (x / (k : ℝ)) := by field_simp
    have h2 : (k : ℝ) * ∫ ω, max 0 (B 0 ω - x / (k : ℝ)) ∂μ ≤ C_B * x * tail μ (B 0) (x / (k : ℝ)) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hBex_k hk_pos.le
    calc ∫ ω, max 0 ((k : ℝ) * A 0 ω - x) ∂μ
        ≤ C_B * x * tail μ (B 0) (x / (k : ℝ)) := hAex_bd.trans h2
      _ ≤ C_B * x * ((((k : ℝ)⁻¹) ^ (-α) + 1) * tail μ (B 0) x) :=
          mul_le_mul_of_nonneg_left hFk (by positivity)
      _ = C_B * (((k : ℝ)⁻¹) ^ (-α) + 1) * x * tail μ (B 0) x := by ring
  have hnt_mul : x * μ.real {ω | x < |netInc k A B 0 ω|} ≤ 2 * x * tail μ (B 0) x := by
    have := mul_le_mul_of_nonneg_left hnt hx_pos.le; linarith
  dsimp only [C]
  linarith

set_option maxHeartbeats 400000 in
/-- For `α ≥ 2`, `T(x) * (E[exp(i u X_0 / x)] - 1) → -(u^2 / 2) = characteristicExponent α u`. -/
theorem scaled_charFun_sub_one_tendsto_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 2 ≤ α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (u : ℝ) :
    Tendsto (fun x : ℝ =>
        (critTime μ A B α k x : ℂ) *
          ((∫ ω, Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) ∂μ) - 1))
      atTop (𝓝 (characteristicExponent α u)) := by
  have hα1 : 1 < α := by linarith
  have hnot_lt2 : ¬ α < 2 := not_lt.mpr hα
  have hce : characteristicExponent α u = ((-(u ^ (2 : ℕ)) / 2 : ℝ) : ℂ) := by
    unfold characteristicExponent; rw [if_neg hnot_lt2]
  rw [hce]
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hX_meas : Measurable (netInc k A B 0) := measurable_netInc hQ.measurableA hQ.measurableB 0
  have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
    unfold netInc
    rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
      integral_const_mul, hQ.meanB, hQ.meanA, mul_one, sub_self]
  obtain ⟨C_ex, hC_ex, hev_ex⟩ := net_abs_tail_integral_le hk hα1 hQ hF hlight
  have hV_pos := V_pos_eventually hk hα1 hQ hF hlight
  have hx2F_oV := V_x_sq_F_littleO hk hα hQ hF hlight
  have hnet_tail : ∀ᶠ x in atTop, μ.real {ω | x < |netInc k A B 0 ω|} ≤ 2 * tail μ (B 0) x := by
    have h1 := (net_abs_tail_equiv hk hα1 hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    exact ((div_lt_iff₀ hFx).mp hx).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (1 / 2) (ε / (|u| ^ 3 + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hV_sv := (V_slowly_varying hk hα hQ hF hlight).2 η hη_pos
  have hV_ratio_close : ∀ᶠ x in atTop, |V μ (A 0) (B 0) (k : ℝ) (η * x) / V μ (A 0) (B 0) (k : ℝ) x - 1| <
      ε / (4 * (u ^ 2 + 1)) :=
    (hV_sv.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < ε / (4 * (u ^ 2 + 1))))).mono fun _ h => by
      simpa [Metric.mem_ball, Real.dist_eq] using h
  have hx2F_small : ∀ᶠ x in atTop,
      x ^ 2 * tail μ (B 0) x / V μ (A 0) (B 0) (k : ℝ) x < ε / (4 * (4 + |u| * C_ex + 1)) :=
    hx2F_oV.eventually (gt_mem_nhds (by positivity))
  have hev_all : ∀ᶠ x in atTop,
      ‖(critTime μ A B α k x : ℂ) *
          ((∫ ω, Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) ∂μ) - 1) -
        ((-(u ^ (2 : ℕ)) / 2 : ℝ) : ℂ)‖ < ε := by
    filter_upwards [hV_pos, hV_ratio_close, hx2F_small, hev_ex, hnet_tail,
      eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
      with x hVx hVrat hx2F hex hnt hx_pos hFx
    set Vx : ℝ := V μ (A 0) (B 0) (k : ℝ) x
    set Vηx : ℝ := V μ (A 0) (B 0) (k : ℝ) (η * x)
    have hT_eq : critTime μ A B α k x = x ^ (2 : ℕ) / Vx := by
      unfold critTime T; simp [hnot_lt2, Vx]
    -- Subtract 0 = i (u / x) E[X_0] from the integrand
    let g : Ω → ℂ := fun ω =>
      Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) - 1 -
        ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I
    have hexp_int : Integrable (fun ω => Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I)) μ :=
      Integrable.of_bound
        ((Complex.continuous_ofReal.measurable.comp
          (((measurable_const.mul hX_meas).div_const x))).mul measurable_const).cexp.aestronglyMeasurable
        1 (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
    have hlin_int : Integrable (fun ω => ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) μ := by
      have h1 : Integrable (fun ω => ((u / x * netInc k A B 0 ω : ℝ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp (hX_int.const_mul (u / x))
      have h2 := h1.mul_const Complex.I
      refine h2.congr (ae_of_all _ fun ω => ?_)
      push_cast; ring
    have hlin_zero : ∫ ω, ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
      have hpt : (fun ω => ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) =
          fun ω => ((u / x : ℝ) : ℂ) * Complex.I * Complex.ofRealCLM (netInc k A B 0 ω) := by
        ext ω; dsimp only [Complex.ofRealCLM_apply]; push_cast; ring
      rw [hpt, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hX_int,
        Complex.ofRealCLM_apply, hX_mean, Complex.ofReal_zero, mul_zero]
    have hg_int : Integrable g μ := (hexp_int.sub (integrable_const (1 : ℂ))).sub hlin_int
    have hcf_eq : (∫ ω, Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) ∂μ) - 1 =
        ∫ ω, g ω ∂μ := by
      dsimp only [g]
      have hsub1 : Integrable (fun ω => Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) - 1) μ :=
        hexp_int.sub (integrable_const (1 : ℂ))
      rw [integral_sub hsub1 hlin_int, hlin_zero, sub_zero,
        integral_sub hexp_int (integrable_const (1 : ℂ)), integral_const, probReal_univ, one_smul]
    -- Partition Ω into S₁ = {|X| ≤ η x}, S₂ = {η x < |X| ≤ x}, S₃ = {x < |X|}
    let S₁ : Set Ω := {ω | |netInc k A B 0 ω| ≤ η * x}
    let S₂ : Set Ω := {ω | η * x < |netInc k A B 0 ω| ∧ |netInc k A B 0 ω| ≤ x}
    let S₃ : Set Ω := {ω | x < |netInc k A B 0 ω|}
    have hS₁_m : MeasurableSet S₁ := measurableSet_le (continuous_abs.measurable.comp hX_meas) measurable_const
    have hS₂_m : MeasurableSet S₂ :=
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hX_meas)).inter
        (measurableSet_le (continuous_abs.measurable.comp hX_meas) measurable_const)
    have hS₃_m : MeasurableSet S₃ := measurableSet_lt measurable_const (continuous_abs.measurable.comp hX_meas)
    have hg_split : ∫ ω, g ω ∂μ = (∫ ω in S₁, g ω ∂μ) + (∫ ω in S₂, g ω ∂μ) + (∫ ω in S₃, g ω ∂μ) := by
      have h12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ω h1 h2 => not_lt_of_ge h1 h2.1
      have h123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr fun ω h12 h3 => by
        rcases h12 with h1 | h2
        · exact not_lt_of_ge (h1.trans ((mul_le_mul_of_nonneg_right hη_lt1.le hx_pos.le).trans_eq (one_mul x))) h3
        · exact not_lt_of_ge h2.2 h3
      have huniv : S₁ ∪ S₂ ∪ S₃ = Set.univ := by
        ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true, S₁, S₂, S₃, Set.mem_setOf_eq]
        by_cases h1 : |netInc k A B 0 ω| ≤ η * x
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : |netInc k A B 0 ω| ≤ x
          · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
          · exact Or.inr (lt_of_not_ge h2)
      rw [← setIntegral_univ, ← huniv,
        setIntegral_union h123 hS₃_m (hg_int.integrableOn) (hg_int.integrableOn),
        setIntegral_union h12 hS₂_m (hg_int.integrableOn) (hg_int.integrableOn)]
    -- V(η x) ≤ V(x) and V(x) - V(η x) = ∫_{S₂} X^2
    have hX2_int_S1 : IntegrableOn (fun ω => (netInc k A B 0 ω) ^ (2 : ℕ)) S₁ μ := by
      refine (integrableOn_const (C := (η * x) ^ 2) (hs := measure_ne_top μ _)).mono'
        (hX_meas.pow_const 2).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hS₁_m] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hX2_int_S2 : IntegrableOn (fun ω => (netInc k A B 0 ω) ^ (2 : ℕ)) S₂ μ := by
      refine (integrableOn_const (C := x ^ 2) (hs := measure_ne_top μ _)).mono'
        (hX_meas.pow_const 2).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hS₂_m] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω.2 2
    have hVη_eq : Vηx = ∫ ω in S₁, (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ := by
      rw [← integral_indicator hS₁_m]
      rfl
    have hVx_eq : Vx = (∫ ω in S₁, (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ) +
        (∫ ω in S₂, (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ) := by
      have h12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ω h1 h2 => not_lt_of_ge h1 h2.1
      have hU : S₁ ∪ S₂ = {ω | |netInc k A B 0 ω| ≤ x} := by
        ext ω; simp only [Set.mem_union, S₁, S₂, Set.mem_setOf_eq]
        constructor
        · rintro (h1 | h2)
          · exact h1.trans (by nlinarith [hη_lt1, hx_pos])
          · exact h2.2
        · intro h; by_cases h1 : |netInc k A B 0 ω| ≤ η * x
          · exact Or.inl h1
          · exact Or.inr ⟨lt_of_not_ge h1, h⟩
      have hVx_ind : Vx = ∫ ω in {ω | |netInc k A B 0 ω| ≤ x}, (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ := by
        have hmX : MeasurableSet {ω | |netInc k A B 0 ω| ≤ x} :=
          measurableSet_le (continuous_abs.measurable.comp hX_meas) measurable_const
        rw [← integral_indicator hmX]
        rfl
      rw [hVx_ind, ← hU, setIntegral_union h12 hS₂_m hX2_int_S1 hX2_int_S2]
    have hVη_le : Vηx ≤ Vx := by
      rw [hVη_eq, hVx_eq]
      linarith [setIntegral_nonneg (μ := μ) hS₂_m fun ω _ => sq_nonneg (netInc k A B 0 ω)]
    have hVη_nn : 0 ≤ Vηx := by
      rw [hVη_eq]; exact setIntegral_nonneg hS₁_m fun ω _ => sq_nonneg _
    -- Bound S₁ remainder: ‖∫_{S₁} g - (-(u^2 / (2 x^2)) * Vηx)‖ ≤ |u|^3 / 6 * η * Vηx / x^2
    have hS₁_bd : ‖(∫ ω in S₁, g ω ∂μ) - ((-(u ^ (2 : ℕ) / (2 * x ^ (2 : ℕ))) * Vηx : ℝ) : ℂ)‖ ≤
        |u| ^ 3 / 6 * η * Vηx / x ^ 2 := by
      have hquad_eq : ((-(u ^ (2 : ℕ) / (2 * x ^ (2 : ℕ))) * Vηx : ℝ) : ℂ) =
          ∫ ω in S₁, -(((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ) ∂μ := by
        have hpt : (fun ω => -(((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ)) =
            fun ω => ((-(u ^ (2 : ℕ) / (2 * x ^ (2 : ℕ))) : ℝ) : ℂ) *
              Complex.ofRealCLM ((netInc k A B 0 ω) ^ (2 : ℕ)) := by
          ext ω; dsimp only [Complex.ofRealCLM_apply]; push_cast; ring
        rw [hpt, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hX2_int_S1,
          Complex.ofRealCLM_apply, ← hVη_eq]
        push_cast; ring
      have hquad_int : IntegrableOn (fun ω => -(((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ)) S₁ μ := by
        have hpt : (fun ω => -(((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ)) =
            fun ω => ((-(u ^ (2 : ℕ) / (2 * x ^ (2 : ℕ))) : ℝ) : ℂ) * ((netInc k A B 0 ω ^ (2 : ℕ) : ℝ) : ℂ) := by
          ext ω; push_cast; ring
        rw [hpt]
        exact (Complex.ofRealCLM.integrable_comp hX2_int_S1).const_mul _
      have hdiff_int : IntegrableOn
          (fun ω => g ω + (((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ)) S₁ μ :=
        (hg_int.integrableOn.sub hquad_int).congr_fun (fun ω _ => by simp [sub_neg_eq_add]) hS₁_m
      rw [hquad_eq, ← integral_sub hg_int.integrableOn hquad_int]
      calc ‖∫ ω in S₁, (g ω - -(((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ)) ∂μ‖
          ≤ ∫ ω in S₁, ‖g ω + (((u * netInc k A B 0 ω / x) ^ (2 : ℕ) / 2 : ℝ) : ℂ)‖ ∂μ := by
            simpa only [sub_neg_eq_add] using norm_integral_le_integral_norm _
        _ ≤ ∫ ω in S₁, (|u| ^ 3 / 6 * η / x ^ 2) * (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ := by
            refine setIntegral_mono_on hdiff_int.norm
              (hX2_int_S1.const_mul _) hS₁_m fun ω hω => ?_
            have h1 := norm_exp_I_sub_quadratic_le (u * netInc k A B 0 ω / x)
            have h2 : |u * netInc k A B 0 ω / x| ^ 3 / 6 ≤
                (|u| ^ 3 / 6 * η / x ^ 2) * (netInc k A B 0 ω) ^ (2 : ℕ) := by
              rw [abs_div, abs_mul, abs_of_pos hx_pos, div_pow, mul_pow]
              have hle : |netInc k A B 0 ω| ≤ η * x := hω
              have h3 : |netInc k A B 0 ω| ^ 3 = |netInc k A B 0 ω| ^ 2 * |netInc k A B 0 ω| := by ring
              rw [h3]
              have hfac : |u| ^ 3 * (|netInc k A B 0 ω| ^ 2 * |netInc k A B 0 ω|) ≤
                  |u| ^ 3 * (|netInc k A B 0 ω| ^ 2 * (η * x)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) (by positivity)
              have hdiv := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hfac (pow_pos hx_pos 3).le)
                (by norm_num : (0 : ℝ) ≤ 6)
              calc |u| ^ 3 * (|netInc k A B 0 ω| ^ 2 * |netInc k A B 0 ω|) / x ^ 3 / 6
                  ≤ |u| ^ 3 * (|netInc k A B 0 ω| ^ 2 * (η * x)) / x ^ 3 / 6 := hdiv
                _ = (|u| ^ 3 / 6 * η / x ^ 2) * |netInc k A B 0 ω| ^ 2 := by field_simp
                _ = (|u| ^ 3 / 6 * η / x ^ 2) * (netInc k A B 0 ω) ^ (2 : ℕ) := by rw [sq_abs]
            simpa only [g, sub_neg_eq_add] using h1.trans h2
        _ = |u| ^ 3 / 6 * η * Vηx / x ^ 2 := by
            rw [integral_const_mul, ← hVη_eq]; ring
    -- Bound S₂: ‖∫_{S₂} g‖ ≤ (u^2 / (2 x^2)) * (Vx - Vηx)
    have hS₂_bd : ‖∫ ω in S₂, g ω ∂μ‖ ≤ u ^ 2 / (2 * x ^ 2) * (Vx - Vηx) := by
      have hVx_sub : ∫ ω in S₂, (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ = Vx - Vηx := by
        linarith [hVx_eq, hVη_eq]
      calc ‖∫ ω in S₂, g ω ∂μ‖
          ≤ ∫ ω in S₂, ‖g ω‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω in S₂, (u ^ 2 / (2 * x ^ 2)) * (netInc k A B 0 ω) ^ (2 : ℕ) ∂μ := by
            refine setIntegral_mono_on hg_int.integrableOn.norm (hX2_int_S2.const_mul _) hS₂_m fun ω _ => ?_
            have h1 := (norm_exp_I_sub_one_sub_I_le (u * netInc k A B 0 ω / x)).trans (min_le_right _ _)
            have h2 : (u * netInc k A B 0 ω / x) ^ 2 / 2 =
                (u ^ 2 / (2 * x ^ 2)) * (netInc k A B 0 ω) ^ (2 : ℕ) := by ring
            rwa [h2] at h1
        _ = u ^ 2 / (2 * x ^ 2) * (Vx - Vηx) := by
            rw [integral_const_mul, hVx_sub]
    -- Bound S₃: ‖∫_{S₃} g‖ ≤ (4 + |u| * C_ex) * F(x)
    have hS₃_bd : ‖∫ ω in S₃, g ω ∂μ‖ ≤ (4 + |u| * C_ex) * tail μ (B 0) x := by
      have hint3 : IntegrableOn (fun ω => 2 + |u| / x * |netInc k A B 0 ω|) S₃ μ :=
        (integrableOn_const (C := (2 : ℝ)) (hs := measure_ne_top μ _)).add
          (hX_int.abs.const_mul _).integrableOn
      calc ‖∫ ω in S₃, g ω ∂μ‖
          ≤ ∫ ω in S₃, ‖g ω‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω in S₃, (2 + |u| / x * |netInc k A B 0 ω|) ∂μ := by
            refine setIntegral_mono_on hg_int.integrableOn.norm hint3 hS₃_m fun ω _ => ?_
            have h1 := (norm_exp_I_sub_one_sub_I_le (u * netInc k A B 0 ω / x)).trans (min_le_left _ _)
            have h2 : |u * netInc k A B 0 ω / x| = |u| / x * |netInc k A B 0 ω| := by
              rw [abs_div, abs_mul, abs_of_pos hx_pos]; ring
            rwa [h2] at h1
        _ = 2 * μ.real S₃ + |u| / x * ∫ ω in S₃, |netInc k A B 0 ω| ∂μ := by
            rw [integral_add (integrableOn_const (C := (2 : ℝ)) (hs := measure_ne_top μ _))
                (hX_int.abs.const_mul _).integrableOn,
              setIntegral_const, smul_eq_mul, mul_comm (μ.real S₃) 2, integral_const_mul]
        _ ≤ 2 * (2 * tail μ (B 0) x) + |u| / x * (C_ex * x * tail μ (B 0) x) := by
            have hset_eq : ∫ ω in S₃, |netInc k A B 0 ω| ∂μ =
                ∫ ω, Set.indicator {ω | x < |netInc k A B 0 ω|} (fun ω => |netInc k A B 0 ω|) ω ∂μ :=
              (integral_indicator hS₃_m).symm
            rw [hset_eq]
            exact add_le_add (mul_le_mul_of_nonneg_left hnt (by norm_num))
              (mul_le_mul_of_nonneg_left hex (by positivity))
        _ = (4 + |u| * C_ex) * tail μ (B 0) x := by field_simp [hx_pos.ne']; ring
    -- Combine all pieces after multiplying by T_x = x^2 / Vx
    rw [hT_eq, hcf_eq, hg_split]
    have hdecomp :
        ((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * ((∫ ω in S₁, g ω ∂μ) + (∫ ω in S₂, g ω ∂μ) + (∫ ω in S₃, g ω ∂μ)) -
          ((-(u ^ (2 : ℕ)) / 2 : ℝ) : ℂ) =
        ((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * ((∫ ω in S₁, g ω ∂μ) - ((-(u ^ (2 : ℕ) / (2 * x ^ (2 : ℕ))) * Vηx : ℝ) : ℂ)) +
        (((-(u ^ (2 : ℕ)) / 2 * (Vηx / Vx - 1) : ℝ)) : ℂ) +
        ((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * (∫ ω in S₂, g ω ∂μ) +
        ((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * (∫ ω in S₃, g ω ∂μ) := by
      have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
      have hVx_ne : (Vx : ℂ) ≠ 0 := by exact_mod_cast hVx.ne'
      push_cast; field_simp [hx_ne, hVx_ne]; ring
    rw [hdecomp]
    have hnorm_T : ‖((x ^ (2 : ℕ) / Vx : ℝ) : ℂ)‖ = x ^ 2 / Vx := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) *
        ((∫ ω in S₁, g ω ∂μ) - ((-(u ^ (2 : ℕ) / (2 * x ^ (2 : ℕ))) * Vηx : ℝ) : ℂ))‖ ≤ ε / 4 := by
      rw [norm_mul, hnorm_T]
      have hstep1 := mul_le_mul_of_nonneg_left hS₁_bd (by positivity : 0 ≤ x ^ 2 / Vx)
      have hstep2 : x ^ 2 / Vx * (|u| ^ 3 / 6 * η * Vηx / x ^ 2) = |u| ^ 3 / 6 * η * (Vηx / Vx) := by
        field_simp
      have hVr_le1 : Vηx / Vx ≤ 1 := (div_le_one hVx).mpr hVη_le
      have hη_bd : η ≤ ε / (|u| ^ 3 + 1) := min_le_right _ _
      have hstep3 : |u| ^ 3 * η ≤ ε := by
        have := mul_le_mul_of_nonneg_left hη_bd (by positivity : 0 ≤ |u| ^ 3)
        have hlt : |u| ^ 3 * (ε / (|u| ^ 3 + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      calc _ ≤ |u| ^ 3 / 6 * η * (Vηx / Vx) := by linarith
        _ ≤ |u| ^ 3 / 6 * η * 1 := mul_le_mul_of_nonneg_left hVr_le1 (by positivity)
        _ ≤ ε / 4 := by linarith
    have h2 : ‖(((-(u ^ (2 : ℕ)) / 2 * (Vηx / Vx - 1) : ℝ)) : ℂ)‖ < ε / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg u),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlt := mul_lt_mul_of_pos_left hVrat (by positivity : 0 < u ^ 2 / 2)
      have hbd : u ^ 2 / 2 * (ε / (4 * (u ^ 2 + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have h3 : ‖((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * (∫ ω in S₂, g ω ∂μ)‖ < ε / 4 := by
      rw [norm_mul, hnorm_T]
      have hstep1 := mul_le_mul_of_nonneg_left hS₂_bd (by positivity : 0 ≤ x ^ 2 / Vx)
      have hstep2 : x ^ 2 / Vx * (u ^ 2 / (2 * x ^ 2) * (Vx - Vηx)) = u ^ 2 / 2 * (1 - Vηx / Vx) := by
        field_simp
      have h1m : 1 - Vηx / Vx ≤ |Vηx / Vx - 1| := by
        have : 1 - Vηx / Vx = -(Vηx / Vx - 1) := by ring
        rw [this]; exact neg_le_abs _
      have hlt := mul_lt_mul_of_pos_left (h1m.trans_lt hVrat) (by positivity : 0 < u ^ 2 / 2)
      have hbd : u ^ 2 / 2 * (ε / (4 * (u ^ 2 + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have h4 : ‖((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * (∫ ω in S₃, g ω ∂μ)‖ < ε / 4 := by
      rw [norm_mul, hnorm_T]
      have hstep1 := mul_le_mul_of_nonneg_left hS₃_bd (by positivity : 0 ≤ x ^ 2 / Vx)
      have hstep2 : x ^ 2 / Vx * ((4 + |u| * C_ex) * tail μ (B 0) x) =
          (4 + |u| * C_ex) * (x ^ 2 * tail μ (B 0) x / Vx) := by ring
      have hlt := mul_lt_mul_of_pos_left hx2F (by positivity : 0 < 4 + |u| * C_ex)
      have hbd : (4 + |u| * C_ex) * (ε / (4 * (4 + |u| * C_ex + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    calc ‖_‖ ≤ ‖_‖ + ‖((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * (∫ ω in S₃, g ω ∂μ)‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖((x ^ (2 : ℕ) / Vx : ℝ) : ℂ) * (∫ ω in S₂, g ω ∂μ)‖) + _ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖_‖ + ‖(((-(u ^ (2 : ℕ)) / 2 * (Vηx / Vx - 1) : ℝ)) : ℂ)‖) + _) + _ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ < ε := by linarith
  rcases eventually_atTop.mp hev_all with ⟨M, hM⟩
  exact ⟨M, fun x hx => by simpa [Complex.dist_eq] using hM x hx⟩

/-- Integration by parts for the stable characteristic exponent (`1 < α < 2`):
    `∫_{z > 0} (i u (exp(i u z) - 1)) * z^(-α) dz = characteristicExponent α u`. -/
lemma integral_charExp_ibp {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (u : ℝ) :
    (∫ z in Set.Ioi (0 : ℝ),
      (((u : ℂ) * Complex.I) * (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1)) *
        ((z ^ (-α) : ℝ) : ℂ)) = characteristicExponent α u := by
  unfold characteristicExponent
  rw [if_pos hα2]
  let g : ℝ → ℂ := fun z =>
    Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I
  let g' : ℝ → ℂ := fun z =>
    ((u : ℂ) * Complex.I) * (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1)
  have hg_deriv : ∀ z : ℝ, HasDerivAt g (g' z) z := fun z => by
    have h1 := hasDerivAt_exp_ofReal_mul_I u z
    have h2 : HasDerivAt (fun s : ℝ => (((u * s : ℝ) : ℂ) * Complex.I)) ((u : ℂ) * Complex.I) z := by
      have ha : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
      have hb := (ha.const_mul (u : ℂ)).mul_const Complex.I
      have heq : (fun s : ℝ => (u : ℂ) * (s : ℂ) * Complex.I) =
          fun s : ℝ => (((u * s : ℝ) : ℂ) * Complex.I) := by ext s; push_cast; ring
      rw [heq] at hb; simpa using hb
    have h3 := (h1.sub (hasDerivAt_const z (1 : ℂ))).sub h2
    exact h3.congr_deriv (by dsimp only [g']; push_cast; ring)
  -- Integrability of both sides on Set.Ioi 0
  have hint_lhs : IntegrableOn (fun z : ℝ => g' z * ((z ^ (-α) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun z : ℝ => g' z * ((z ^ (-α) : ℝ) : ℂ)) (Set.Ioc 0 1) volume := by
      have hdom : IntegrableOn (fun z : ℝ => u ^ 2 * z ^ (1 - α)) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 1 - α)).1.const_mul (u ^ 2)
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact ((continuousOn_const.mul (((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const).cexp.sub continuous_const).continuousOn).mul
          (Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_id.rpow_const fun z hz => Or.inl (ne_of_gt hz.1)) (Set.mapsTo_univ _ _)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        dsimp only [g']
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
        have hbd := (norm_exp_I_sub_one_le (u * z)).trans (min_le_right _ _)
        rw [abs_mul, abs_of_pos hz.1] at hbd
        have hpow : z * z ^ (-α) = z ^ (1 - α) := by
          rw [← Real.rpow_one_add' hz.1.le (by linarith : (1 : ℝ) + -α ≠ 0)]
          ring_nf
        calc |u| * ‖Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1‖ * z ^ (-α)
            ≤ |u| * (|u| * z) * z ^ (-α) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)) (Real.rpow_nonneg hz.1.le _)
          _ = u ^ 2 * (z * z ^ (-α)) := by rw [← sq_abs u]; ring
          _ = u ^ 2 * z ^ (1 - α) := by rw [hpow]
    have h2 : IntegrableOn (fun z : ℝ => g' z * ((z ^ (-α) : ℝ) : ℂ)) (Set.Ioi 1) volume := by
      have hdom : IntegrableOn (fun z : ℝ => (2 * |u|) * z ^ (-α)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) one_pos).const_mul _
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact ((continuousOn_const.mul (((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const).cexp.sub continuous_const).continuousOn).mul
          (Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_id.rpow_const fun z hz => Or.inl (ne_of_gt (lt_trans one_pos hz))) (Set.mapsTo_univ _ _)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz_pos : 0 < z := lt_trans one_pos hz
        dsimp only [g']
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
        have hbd := (norm_exp_I_sub_one_le (u * z)).trans (min_le_left _ _)
        calc |u| * ‖Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1‖ * z ^ (-α)
            ≤ |u| * 2 * z ^ (-α) := by gcongr
          _ = (2 * |u|) * z ^ (-α) := by ring
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]; exact h1.union h2
  have hint_rhs : IntegrableOn (fun z : ℝ => ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun z : ℝ => ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) (Set.Ioc 0 1) volume := by
      have hdom : IntegrableOn (fun z : ℝ => (α * u ^ 2 / 2) * z ^ (1 - α)) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 1 - α)).1.const_mul _
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact ((Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.mul
          (continuousOn_id.rpow_const fun z hz => Or.inl (ne_of_gt hz.1))) (Set.mapsTo_univ _ _)).mul
          ((((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const).cexp.sub continuous_const).sub
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).continuousOn)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1.le _))]
        have hbd := (norm_exp_I_sub_one_sub_I_le (u * z)).trans (min_le_right _ _)
        have hpow : z ^ (-α - 1) * z ^ 2 = z ^ (1 - α) := by
          rw [show (z ^ (2 : ℕ) : ℝ) = z ^ (2 : ℝ) from (Real.rpow_natCast z 2).symm,
            ← Real.rpow_add hz.1]
          ring_nf
        calc α * z ^ (-α - 1) * ‖g z‖
            ≤ α * z ^ (-α - 1) * ((u * z) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hbd (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1.le _))
          _ = (α * u ^ 2 / 2) * (z ^ (-α - 1) * z ^ 2) := by ring
          _ = (α * u ^ 2 / 2) * z ^ (1 - α) := by rw [hpow]
    have h2 : IntegrableOn (fun z : ℝ => ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) (Set.Ioi 1) volume := by
      have hdom : IntegrableOn (fun z : ℝ => (α * (2 + |u|)) * z ^ (-α)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) one_pos).const_mul _
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact ((Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.mul
          (continuousOn_id.rpow_const fun z hz => Or.inl (ne_of_gt (lt_trans one_pos hz)))) (Set.mapsTo_univ _ _)).mul
          ((((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const).cexp.sub continuous_const).sub
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).continuousOn)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz1 : 1 ≤ z := le_of_lt hz
        have hz_pos : 0 < z := lt_trans one_pos hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hz_pos.le _))]
        have hbd := (norm_exp_I_sub_one_sub_I_le (u * z)).trans (min_le_left _ _)
        rw [abs_mul, abs_of_pos hz_pos] at hbd
        have h2uz : 2 + |u| * z ≤ (2 + |u|) * z := by nlinarith
        have hpow : z ^ (-α - 1) * z = z ^ (-α) := by
          rw [← Real.rpow_add_one hz_pos.ne']
          ring_nf
        calc α * z ^ (-α - 1) * ‖g z‖
            ≤ α * z ^ (-α - 1) * ((2 + |u|) * z) := by
              exact mul_le_mul_of_nonneg_left (hbd.trans h2uz) (by positivity)
          _ = (α * (2 + |u|)) * (z ^ (-α - 1) * z) := by ring
          _ = (α * (2 + |u|)) * z ^ (-α) := by rw [hpow]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]; exact h1.union h2
  -- Integration by parts on [1 / (n + 2), n + 2] and pass to n → ∞
  have hIBP_n : ∀ n : ℕ,
      let a : ℝ := 1 / ((n : ℝ) + 2)
      let b : ℝ := (n : ℝ) + 2
      (∫ z in a..b, g' z * ((z ^ (-α) : ℝ) : ℂ)) =
        g b * ((b ^ (-α) : ℝ) : ℂ) - g a * ((a ^ (-α) : ℝ) : ℂ) +
        ∫ z in a..b, ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z := fun n => by
    intro a b
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hab : a ≤ b := by
      dsimp only [a, b]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      exact (div_le_one (by linarith)).mpr h1 |>.trans h1
    have hderiv_pow : ∀ z ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ)) (((-α * z ^ (-α - 1) : ℝ) : ℂ)) z := fun z hz => by
      rw [Set.uIcc_of_le hab] at hz
      have hz_pos : 0 < z := lt_of_lt_of_le ha_pos hz.1
      have hr := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hz_pos.ne')
      simpa using hr.ofReal_comp
    have hprod_deriv : ∀ z ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => g s * ((s ^ (-α) : ℝ) : ℂ))
          (g' z * ((z ^ (-α) : ℝ) : ℂ) - ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) z := fun z hz => by
      have hp := (hg_deriv z).mul (hderiv_pow z hz)
      exact hp.congr_deriv (by push_cast; ring)
    have hint1 : IntervalIntegrable (fun z : ℝ => g' z * ((z ^ (-α) : ℝ) : ℂ)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hint_lhs.mono_set fun z hz => lt_trans ha_pos hz.1
    have hint2 : IntervalIntegrable (fun z : ℝ => ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hint_rhs.mono_set fun z hz => lt_trans ha_pos hz.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    linear_combination hftc
  -- Take n → ∞ using dominated convergence on Set.Ioi 0
  have hlim_lhs : Tendsto (fun n : ℕ => ∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2),
      g' z * ((z ^ (-α) : ℝ) : ℂ)) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), g' z * ((z ^ (-α) : ℝ) : ℂ))) := by
    have hrew : ∀ n : ℕ, (∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), g' z * ((z ^ (-α) : ℝ) : ℂ)) =
        ∫ z in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) (fun z => g' z * ((z ^ (-α) : ℝ) : ℂ)) z := by
      intro n
      have ha_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hab : 1 / ((n : ℝ) + 2) ≤ (n : ℝ) + 2 :=
        ((div_le_one (by positivity)).mpr (by linarith)).trans (by linarith)
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (fun z hz => Set.mem_Ioi.mpr (lt_trans ha_pos (Set.mem_Ioc.mp hz).1)),
        intervalIntegral.integral_of_le hab]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g' z * ((z ^ (-α) : ℝ) : ℂ)‖)
      (fun n => hint_lhs.aestronglyMeasurable.indicator measurableSet_Ioc) hint_lhs.norm
      (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 2) < z ∧ z ≤ (n : ℝ) + 2 := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (h1.eventually (gt_mem_nhds hz)).and (h2.eventually (eventually_ge_atTop z))
    filter_upwards [hev] with n ⟨hn1, hn2⟩
    rw [Set.indicator_of_mem (show z ∈ Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) from ⟨hn1, hn2⟩)]
  have hlim_rhs : Tendsto (fun n : ℕ => ∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2),
      ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z)) := by
    have hrew : ∀ n : ℕ, (∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) =
        ∫ z in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2))
            (fun z => ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z) z := by
      intro n
      have ha_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hab : 1 / ((n : ℝ) + 2) ≤ (n : ℝ) + 2 :=
        ((div_le_one (by positivity)).mpr (by linarith)).trans (by linarith)
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (fun z hz => Set.mem_Ioi.mpr (lt_trans ha_pos (Set.mem_Ioc.mp hz).1)),
        intervalIntegral.integral_of_le hab]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖((α * z ^ (-α - 1) : ℝ) : ℂ) * g z‖)
      (fun n => hint_rhs.aestronglyMeasurable.indicator measurableSet_Ioc) hint_rhs.norm
      (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 2) < z ∧ z ≤ (n : ℝ) + 2 := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (h1.eventually (gt_mem_nhds hz)).and (h2.eventually (eventually_ge_atTop z))
    filter_upwards [hev] with n ⟨hn1, hn2⟩
    rw [Set.indicator_of_mem (show z ∈ Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) from ⟨hn1, hn2⟩)]
  -- Boundary terms vanish: g(b) b^(-α) → 0 and g(a) a^(-α) → 0
  have hbdry_b : Tendsto (fun n : ℕ => g ((n : ℝ) + 2) * ((((n : ℝ) + 2) ^ (-α) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun n : ℕ => (2 + |u|) * ((n : ℝ) + 2) ^ (1 - α)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ (1 - α)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < α - 1) |>.congr fun x => by ring_nf
      have hcomp := hpow.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using hcomp.const_mul (2 + |u|)
    refine squeeze_zero_norm (fun n => ?_) hlim0
    have hb_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hb1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
    have h1 := (norm_exp_I_sub_one_sub_I_le (u * ((n : ℝ) + 2))).trans (min_le_left _ _)
    rw [abs_mul, abs_of_pos hb_pos] at h1
    have h2 : 2 + |u| * ((n : ℝ) + 2) ≤ (2 + |u|) * ((n : ℝ) + 2) := by nlinarith
    have hpow : ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ (-α) = ((n : ℝ) + 2) ^ (1 - α) := by
      rw [← Real.rpow_one_add' hb_pos.le (by linarith : (1 : ℝ) + -α ≠ 0)]
      ring_nf
    calc ‖g ((n : ℝ) + 2)‖ * ((n : ℝ) + 2) ^ (-α)
        ≤ ((2 + |u|) * ((n : ℝ) + 2)) * ((n : ℝ) + 2) ^ (-α) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hb_pos.le _)
      _ = (2 + |u|) * (((n : ℝ) + 2) * ((n : ℝ) + 2) ^ (-α)) := by ring
      _ = (2 + |u|) * ((n : ℝ) + 2) ^ (1 - α) := by rw [hpow]
  have hbdry_a : Tendsto (fun n : ℕ => g (1 / ((n : ℝ) + 2)) * (((1 / ((n : ℝ) + 2)) ^ (-α) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun n : ℕ => (u ^ 2 / 2) * (1 / ((n : ℝ) + 2)) ^ (2 - α)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hpow : Tendsto (fun x : ℝ => x ^ (2 - α)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : (2 - α : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - α)).tendsto 0
      simpa using (hpow.comp hbase).const_mul (u ^ 2 / 2)
    refine squeeze_zero_norm (fun n => ?_) hlim0
    have ha_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _)]
    have h1 := (norm_exp_I_sub_one_sub_I_le (u * (1 / ((n : ℝ) + 2)))).trans (min_le_right _ _)
    have hpow : (1 / ((n : ℝ) + 2)) ^ (2 : ℕ) * (1 / ((n : ℝ) + 2)) ^ (-α) =
        (1 / ((n : ℝ) + 2)) ^ (2 - α) := by
      rw [show (1 / ((n : ℝ) + 2)) ^ (2 : ℕ) = (1 / ((n : ℝ) + 2)) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
        ← Real.rpow_add ha_pos]
      ring_nf
    calc ‖g (1 / ((n : ℝ) + 2))‖ * (1 / ((n : ℝ) + 2)) ^ (-α)
        ≤ ((u * (1 / ((n : ℝ) + 2))) ^ 2 / 2) * (1 / ((n : ℝ) + 2)) ^ (-α) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha_pos.le _)
      _ = (u ^ 2 / 2) * ((1 / ((n : ℝ) + 2)) ^ (2 : ℕ) * (1 / ((n : ℝ) + 2)) ^ (-α)) := by ring
      _ = (u ^ 2 / 2) * (1 / ((n : ℝ) + 2)) ^ (2 - α) := by rw [hpow]
  have hlim_comb : Tendsto (fun n : ℕ =>
      g ((n : ℝ) + 2) * ((((n : ℝ) + 2) ^ (-α) : ℝ) : ℂ) -
      g (1 / ((n : ℝ) + 2)) * (((1 / ((n : ℝ) + 2)) ^ (-α) : ℝ) : ℂ) +
      ∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z)
      atTop (𝓝 (∫ z in Set.Ioi (0 : ℝ), ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z)) := by
    simpa using (hbdry_b.sub hbdry_a).add hlim_rhs
  have hlim_eq : Tendsto (fun n : ℕ => ∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2),
      g' z * ((z ^ (-α) : ℝ) : ℂ)) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), ((α * z ^ (-α - 1) : ℝ) : ℂ) * g z)) :=
    hlim_comb.congr fun n => (hIBP_n n).symm
  exact tendsto_nhds_unique hlim_lhs hlim_eq

set_option maxHeartbeats 500000 in
/-- For `1 < α < 2`, `T(x) * (E[exp(i u X_0 / x)] - 1) → characteristicExponent α u`. -/
theorem scaled_charFun_sub_one_tendsto_stable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα1 : 1 < α) (hα2 : α < 2)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (u : ℝ) :
    Tendsto (fun x : ℝ =>
        (critTime μ A B α k x : ℂ) *
          ((∫ ω, Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) ∂μ) - 1))
      atTop (𝓝 (characteristicExponent α u)) := by
  have hX_meas : Measurable (netInc k A B 0) := measurable_netInc hQ.measurableA hQ.measurableB 0
  have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
    unfold netInc
    rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
      integral_const_mul, hQ.meanB, hQ.meanA, mul_one, sub_self]
  let hp : ℝ → ℂ := fun z => ((u : ℂ) * Complex.I) * (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1)
  let hm : ℝ → ℂ := fun z => -(((u : ℂ) * Complex.I) * (Complex.exp (((-(u * z) : ℝ) : ℂ) * Complex.I) - 1))
  have hhp_cont : Continuous hp :=
    continuous_const.mul (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const).cexp.sub continuous_const)
  have hhm_cont : Continuous hm :=
    (continuous_const.mul (((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id).neg).mul continuous_const).cexp.sub continuous_const)).neg
  have hhp_bd : ∀ z : ℝ, 0 ≤ z → ‖hp z‖ ≤ min (2 * |u|) (u ^ 2 * z) := fun z hz => by
    dsimp only [hp]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have h1 := norm_exp_I_sub_one_le (u * z)
    refine le_min ?_ ?_
    · calc |u| * ‖Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |u| * 2 :=
            mul_le_mul_of_nonneg_left (h1.trans (min_le_left _ _)) (abs_nonneg u)
        _ = 2 * |u| := by ring
    · calc |u| * ‖Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |u| * |u * z| :=
            mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) (abs_nonneg u)
        _ = u ^ 2 * z := by rw [abs_mul, abs_of_nonneg hz, ← sq_abs u]; ring
  have hhm_bd : ∀ z : ℝ, 0 ≤ z → ‖hm z‖ ≤ min (2 * |u|) (u ^ 2 * z) := fun z hz => by
    dsimp only [hm]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have h1 := norm_exp_I_sub_one_le (-(u * z))
    refine le_min ?_ ?_
    · calc |u| * ‖Complex.exp (((-(u * z) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |u| * 2 :=
            mul_le_mul_of_nonneg_left (h1.trans (min_le_left _ _)) (abs_nonneg u)
        _ = 2 * |u| := by ring
    · calc |u| * ‖Complex.exp (((-(u * z) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |u| * |-(u * z)| :=
            mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) (abs_nonneg u)
        _ = u ^ 2 * z := by rw [abs_neg, abs_mul, abs_of_nonneg hz, ← sq_abs u]; ring
  -- Layer-cake Fubini representation for x > 0:
  -- E[exp(i u X / x) - 1] = ∫_{z > 0} (hp z * P(X > z x) + hm z * P(-X > z x)) dz
  have hfubini : ∀ x > (0 : ℝ),
      (∫ ω, Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) ∂μ) - 1 =
        ∫ z in Set.Ioi (0 : ℝ),
          (hp z * (μ.real {ω | z * x < netInc k A B 0 ω} : ℂ) +
           hm z * (μ.real {ω | z * x < -(netInc k A B 0 ω)} : ℂ)) := by
    intro x hx
    let g : Ω → ℂ := fun ω =>
      Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) - 1 -
        ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I
    have hexp_int : Integrable (fun ω => Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I)) μ :=
      Integrable.of_bound
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul hX_meas).div_const x)).mul measurable_const).cexp.aestronglyMeasurable
        1 (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
    have hlin_int : Integrable (fun ω => ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) μ := by
      have h1 : Integrable (fun ω => ((u / x * netInc k A B 0 ω : ℝ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp (hX_int.const_mul (u / x))
      refine (h1.mul_const Complex.I).congr (ae_of_all _ fun ω => ?_)
      push_cast; ring
    have hlin_zero : ∫ ω, ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
      have hpt : (fun ω => ((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) =
          fun ω => ((u / x : ℝ) : ℂ) * Complex.I * Complex.ofRealCLM (netInc k A B 0 ω) := by
        ext ω; dsimp only [Complex.ofRealCLM_apply]; push_cast; ring
      rw [hpt, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hX_int,
        Complex.ofRealCLM_apply, hX_mean, Complex.ofReal_zero, mul_zero]
    have hcf_eq : (∫ ω, Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) ∂μ) - 1 =
        ∫ ω, g ω ∂μ := by
      dsimp only [g]
      have hsub1 : Integrable (fun ω => Complex.exp (((u * netInc k A B 0 ω / x : ℝ) : ℂ) * Complex.I) - 1) μ :=
        hexp_int.sub (integrable_const (1 : ℂ))
      rw [integral_sub hsub1 hlin_int, hlin_zero, sub_zero,
        integral_sub hexp_int (integrable_const (1 : ℂ)), integral_const, probReal_univ, one_smul]
    -- Pointwise FTC representation of g ω as an integral over z ∈ Ioi 0
    let K : Ω × ℝ → ℂ := fun p =>
      (if p.2 * x < netInc k A B 0 p.1 then hp p.2 else 0) +
      (if p.2 * x < -(netInc k A B 0 p.1) then hm p.2 else 0)
    have hpt_g : ∀ ω : Ω, g ω = ∫ z in Set.Ioi (0 : ℝ), K (ω, z) := fun ω => by
      set y : ℝ := netInc k A B 0 ω / x
      have hg_val : g ω = Complex.exp (((u * y : ℝ) : ℂ) * Complex.I) - 1 - ((u * y : ℝ) : ℂ) * Complex.I := by
        dsimp only [g, y]; congr 2 <;> ring_nf
      rw [hg_val]
      by_cases hy : 0 ≤ y
      · have hK_eq : ∀ z ∈ Set.Ioi (0 : ℝ), K (ω, z) = Set.indicator (Set.Ioo 0 y) hp z := fun z hz => by
          have h1 : z * x < netInc k A B 0 ω ↔ z < y := by dsimp only [y]; rw [lt_div_iff₀ hx]
          have h2 : ¬ (z * x < -(netInc k A B 0 ω)) := by
            have hX_nn : 0 ≤ netInc k A B 0 ω := (div_nonneg_iff.mp hy).elim (fun h => h.1) (fun h => by linarith)
            linarith [mul_pos (Set.mem_Ioi.mp hz) hx]
          dsimp only [K]
          rw [if_neg h2, add_zero]
          by_cases hzy : z < y
          · rw [if_pos (h1.mpr hzy), Set.indicator_of_mem (show z ∈ Set.Ioo 0 y from ⟨hz, hzy⟩)]
          · rw [if_neg (mt h1.mp hzy), Set.indicator_of_notMem (fun h => hzy h.2)]
        rw [setIntegral_congr_fun measurableSet_Ioi hK_eq, setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (fun z hz => hz.1), setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hy]
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
            HasDerivAt (fun s : ℝ => Complex.exp (((u * s : ℝ) : ℂ) * Complex.I) - 1 -
                ((u * s : ℝ) : ℂ) * Complex.I) (hp t) t := fun t _ => by
          have h1 := hasDerivAt_exp_ofReal_mul_I u t
          have h2 : HasDerivAt (fun s : ℝ => (((u * s : ℝ) : ℂ) * Complex.I)) ((u : ℂ) * Complex.I) t := by
            have ha := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (u : ℂ) |>.mul_const Complex.I
            simp only [Complex.ofRealCLM_apply] at ha
            have heq : (fun s : ℝ => (u : ℂ) * (s : ℂ) * Complex.I) =
                fun s : ℝ => (((u * s : ℝ) : ℂ) * Complex.I) := by ext s; push_cast; ring
            rw [heq] at ha; exact ha.congr_deriv (by simp)
          exact ((h1.sub (hasDerivAt_const t (1 : ℂ))).sub h2).congr_deriv (by dsimp only [hp]; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hhp_cont.intervalIntegrable 0 y)
        simpa using hftc.symm
      · push Not at hy
        have hK_eq : ∀ z ∈ Set.Ioi (0 : ℝ), K (ω, z) = Set.indicator (Set.Ioo 0 (-y)) hm z := fun z hz => by
          have h1 : ¬ (z * x < netInc k A B 0 ω) := by
            have hX_neg : netInc k A B 0 ω < 0 := (div_neg_iff.mp hy).elim (fun h => by linarith) (fun h => h.1)
            linarith [mul_pos (Set.mem_Ioi.mp hz) hx]
          have h2 : z * x < -(netInc k A B 0 ω) ↔ z < -y := by
            dsimp only [y]; rw [← neg_div, lt_div_iff₀ hx]
          dsimp only [K]
          rw [if_neg h1, zero_add]
          by_cases hzy : z < -y
          · rw [if_pos (h2.mpr hzy), Set.indicator_of_mem (show z ∈ Set.Ioo 0 (-y) from ⟨hz, hzy⟩)]
          · rw [if_neg (mt h2.mp hzy), Set.indicator_of_notMem (fun h => hzy h.2)]
        rw [setIntegral_congr_fun measurableSet_Ioi hK_eq, setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (fun z hz => hz.1), setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : 0 ≤ -y)]
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (-y),
            HasDerivAt (fun s : ℝ => Complex.exp (((-(u * s) : ℝ) : ℂ) * Complex.I) - 1 -
                ((-(u * s) : ℝ) : ℂ) * Complex.I) (hm t) t := fun t _ => by
          have h1 := hasDerivAt_exp_ofReal_mul_I (-u) t
          have heq1 : (fun s : ℝ => Complex.exp ((((-u) * s : ℝ) : ℂ) * Complex.I)) =
              fun s : ℝ => Complex.exp (((-(u * s) : ℝ) : ℂ) * Complex.I) := by ext s; ring_nf
          rw [heq1] at h1
          have h2 : HasDerivAt (fun s : ℝ => (((-(u * s) : ℝ) : ℂ) * Complex.I)) (-(u : ℂ) * Complex.I) t := by
            have ha := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(u : ℂ)) |>.mul_const Complex.I
            simp only [Complex.ofRealCLM_apply] at ha
            have heq : (fun s : ℝ => -(u : ℂ) * (s : ℂ) * Complex.I) =
                fun s : ℝ => (((-(u * s) : ℝ) : ℂ) * Complex.I) := by ext s; push_cast; ring
            rw [heq] at ha; exact ha.congr_deriv (by simp)
          exact ((h1.sub (hasDerivAt_const t (1 : ℂ))).sub h2).congr_deriv (by dsimp only [hm]; push_cast; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hhm_cont.intervalIntegrable 0 (-y))
        have heq_y : -(u * (-y)) = u * y := by ring
        simpa [heq_y] using hftc.symm
    -- Justify Fubini on μ.prod (volume.restrict (Set.Ioi 0))
    have hK_meas : Measurable K := by
      have hm1 : MeasurableSet {p : Ω × ℝ | p.2 * x < netInc k A B 0 p.1} :=
        measurableSet_lt (measurable_snd.mul measurable_const) (hX_meas.comp measurable_fst)
      have hm2 : MeasurableSet {p : Ω × ℝ | p.2 * x < -(netInc k A B 0 p.1)} :=
        measurableSet_lt (measurable_snd.mul measurable_const) (hX_meas.comp measurable_fst).neg
      exact (Measurable.ite hm1 (hhp_cont.measurable.comp measurable_snd) measurable_const).add
        (Measurable.ite hm2 (hhm_cont.measurable.comp measurable_snd) measurable_const)
    have hK_int : Integrable K (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine (integrable_prod_iff hK_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · refine ae_of_all _ fun ω => ?_
        have hdom : IntegrableOn (fun z : ℝ => Set.indicator (Set.Ioo 0 (|netInc k A B 0 ω| / x)) (fun _ => 2 * |u|) z)
            (Set.Ioi (0 : ℝ)) volume := by
          rw [integrableOn_indicator_iff measurableSet_Ioo]
          exact integrableOn_const (C := 2 * |u|)
            (hs := (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ioo_lt_top).ne)
        refine hdom.mono' (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hnn : 0 ≤ z := le_of_lt hz
        by_cases hlt : z < |netInc k A B 0 ω| / x
        · rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 (|netInc k A B 0 ω| / x) from ⟨hz, hlt⟩)]
          dsimp only [K]
          by_cases hp1 : z * x < netInc k A B 0 ω
          · have hm1 : ¬ (z * x < -(netInc k A B 0 ω)) := by linarith [mul_pos hz hx]
            rw [if_pos hp1, if_neg hm1, add_zero]
            exact (hhp_bd z hnn).trans (min_le_left _ _)
          · rw [if_neg hp1, zero_add]
            split_ifs
            · exact (hhm_bd z hnn).trans (min_le_left _ _)
            · simp
        · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
          have hge : |netInc k A B 0 ω| ≤ z * x := (div_le_iff₀ hx).mp (not_lt.mp hlt)
          have hp1 : ¬ (z * x < netInc k A B 0 ω) := not_lt.mpr ((le_abs_self _).trans hge)
          have hm1 : ¬ (z * x < -(netInc k A B 0 ω)) := not_lt.mpr ((neg_le_abs _).trans hge)
          dsimp only [K]; rw [if_neg hp1, if_neg hm1, add_zero, norm_zero]
      · refine (hX_int.abs.const_mul (2 * |u| / x)).mono' ?_ ?_
        · exact ((hK_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
        · refine ae_of_all _ fun ω => ?_
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hle : ∫ z in Set.Ioi (0 : ℝ), ‖K (ω, z)‖ ≤
              ∫ z in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo 0 (|netInc k A B 0 ω| / x)) (fun _ => 2 * |u|) z := by
            have hdom_int : IntegrableOn (fun z : ℝ => Set.indicator (Set.Ioo 0 (|netInc k A B 0 ω| / x))
                (fun _ => 2 * |u|) z) (Set.Ioi (0 : ℝ)) volume := by
              rw [integrableOn_indicator_iff measurableSet_Ioo]
              exact integrableOn_const (C := 2 * |u|)
                (hs := (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ioo_lt_top).ne)
            have hKω_int : IntegrableOn (fun z => ‖K (ω, z)‖) (Set.Ioi (0 : ℝ)) volume := by
              refine hdom_int.mono' (hK_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable.restrict ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              by_cases hlt : z < |netInc k A B 0 ω| / x
              · rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 (|netInc k A B 0 ω| / x) from ⟨hz, hlt⟩)]
                dsimp only [K]
                by_cases hp1 : z * x < netInc k A B 0 ω
                · have hm1 : ¬ (z * x < -(netInc k A B 0 ω)) := by linarith [mul_pos hz hx]
                  rw [if_pos hp1, if_neg hm1, add_zero]; exact (hhp_bd z hz.le).trans (min_le_left _ _)
                · rw [if_neg hp1, zero_add]; split_ifs
                  · exact (hhm_bd z hz.le).trans (min_le_left _ _)
                  · simp
              · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
                have hge : |netInc k A B 0 ω| ≤ z * x := (div_le_iff₀ hx).mp (not_lt.mp hlt)
                have hp1 : ¬ (z * x < netInc k A B 0 ω) := not_lt.mpr ((le_abs_self _).trans hge)
                have hm1 : ¬ (z * x < -(netInc k A B 0 ω)) := not_lt.mpr ((neg_le_abs _).trans hge)
                dsimp only [K]; rw [if_neg hp1, if_neg hm1, add_zero, norm_zero]
            refine setIntegral_mono_on hKω_int hdom_int measurableSet_Ioi fun z hz => ?_
            by_cases hlt : z < |netInc k A B 0 ω| / x
            · rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 (|netInc k A B 0 ω| / x) from ⟨hz, hlt⟩)]
              dsimp only [K]
              by_cases hp1 : z * x < netInc k A B 0 ω
              · have hm1 : ¬ (z * x < -(netInc k A B 0 ω)) := by linarith [mul_pos hz hx]
                rw [if_pos hp1, if_neg hm1, add_zero]; exact (hhp_bd z hz.le).trans (min_le_left _ _)
              · rw [if_neg hp1, zero_add]; split_ifs
                · exact (hhm_bd z hz.le).trans (min_le_left _ _)
                · simp
            · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
              have hge : |netInc k A B 0 ω| ≤ z * x := (div_le_iff₀ hx).mp (not_lt.mp hlt)
              have hp1 : ¬ (z * x < netInc k A B 0 ω) := not_lt.mpr ((le_abs_self _).trans hge)
              have hm1 : ¬ (z * x < -(netInc k A B 0 ω)) := not_lt.mpr ((neg_le_abs _).trans hge)
              dsimp only [K]; rw [if_neg hp1, if_neg hm1, add_zero, norm_zero]
          have heval : ∫ z in Set.Ioi (0 : ℝ),
              Set.indicator (Set.Ioo 0 (|netInc k A B 0 ω| / x)) (fun _ => 2 * |u|) z =
              2 * |u| / x * |netInc k A B 0 ω| := by
            rw [setIntegral_indicator measurableSet_Ioo,
              Set.inter_eq_right.mpr (fun z hz => hz.1), setIntegral_const, Real.volume_real_Ioo,
              sub_zero, max_eq_left (div_nonneg (abs_nonneg _) hx.le), smul_eq_mul]
            ring
          exact hle.trans_eq heval
    rw [hcf_eq]
    simp_rw [hpt_g]
    rw [integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    have hmp : MeasurableSet {ω | z * x < netInc k A B 0 ω} := measurableSet_lt measurable_const hX_meas
    have hmm : MeasurableSet {ω | z * x < -(netInc k A B 0 ω)} := measurableSet_lt measurable_const hX_meas.neg
    have hptK : ∀ ω, K (ω, z) =
        Set.indicator {ω | z * x < netInc k A B 0 ω} (fun _ => hp z) ω +
        Set.indicator {ω | z * x < -(netInc k A B 0 ω)} (fun _ => hm z) ω := fun ω => by
      dsimp only [K, Set.indicator]; rfl
    simp_rw [hptK]
    rw [integral_add ((integrable_const _).indicator hmp) ((integrable_const _).indicator hmm),
      integral_indicator_const _ hmp, integral_indicator_const _ hmm,
      Complex.real_smul, Complex.real_smul]
    ring
  -- Dominated convergence with uniform Potter majorant
  have hα0 : 0 < α := by linarith
  set ζ : ℝ := min ((α - 1) / 2) ((2 - α) / 2)
  have hζ : 0 < ζ := lt_min (by linarith) (by linarith)
  have hα_sub : 1 < α - ζ := by have : ζ ≤ (α - 1) / 2 := min_le_left _ _; linarith
  have hα_add : α + ζ < 2 := by have : ζ ≤ (2 - α) / 2 := min_le_right _ _; linarith
  obtain ⟨x₀, hx₀, C₁, hC₁, C₂, hC₂, hpot⟩ :=
    regularServiceTail_potter_ge_one hα0 (tail_antitone μ (B 0)) hF hζ
  have habs_ev : ∀ᶠ y in atTop, μ.real {ω | y < |netInc k A B 0 ω|} ≤ 2 * tail μ (B 0) y := by
    have h1 := (net_abs_tail_equiv hk hα1 hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [h1, regularServiceTail_pos hF] with y hy hFy
    exact ((div_lt_iff₀ hFy).mp hy).le
  rcases eventually_atTop.mp habs_ev with ⟨x₁, hx₁⟩
  rcases eventually_atTop.mp (regularServiceTail_pos hF) with ⟨x₂, hx₂⟩
  set X₀ : ℝ := max (max x₀ x₁) (max x₂ 1)
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le one_pos ((le_max_right x₂ 1).trans (le_max_right _ _))
  have hFX₀_pos : 0 < tail μ (B 0) X₀ := hx₂ X₀ ((le_max_left x₂ 1).trans (le_max_right _ _))
  have hX₀_x₀ : x₀ ≤ X₀ := (le_max_left x₀ x₁).trans (le_max_left _ _)
  have hX₀_x₁ : x₁ ≤ X₀ := (le_max_right x₀ x₁).trans (le_max_left _ _)
  set C_hi : ℝ := 2 * C₂
  set C_lo : ℝ := max (2 / C₁) (1 / (C₁ * tail μ (B 0) X₀))
  have hC_hi_pos : 0 < C_hi := by positivity
  have hC_lo_pos : 0 < C_lo := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Uniform Potter bound on P(|X_0| > z x) / F(x) for all x ≥ X₀ and z > 0
  have hunif_pot : ∀ x ≥ X₀, ∀ z > (0 : ℝ),
      μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x ≤
        if z < 1 then C_lo * z ^ (-α - ζ) else C_hi * z ^ (-α + ζ) := by
    intro x hx z hz
    have hx_pos : 0 < x := lt_of_lt_of_le hX₀_pos hx
    have hFx_pos : 0 < tail μ (B 0) x := hx₂ x (((le_max_left x₂ 1).trans (le_max_right _ _)).trans hx)
    by_cases hz1 : z < 1
    · rw [if_pos hz1]
      by_cases hzx : X₀ ≤ z * x
      · have hzx_x₀ : x₀ ≤ z * x := hX₀_x₀.trans hzx
        have hzx_x₁ : x₁ ≤ z * x := hX₀_x₁.trans hzx
        have h1 := hx₁ (z * x) hzx_x₁
        have hp := hpot (z * x) hzx_x₀ (1 / z) ((one_le_div hz).mpr hz1.le)
        have hmul_eq : (1 / z) * (z * x) = x := by field_simp
        rw [hmul_eq] at hp
        have hFzx_pos : 0 < tail μ (B 0) (z * x) :=
          hx₂ (z * x) (((le_max_left x₂ 1).trans (le_max_right _ _)).trans hzx)
        have hratio : tail μ (B 0) (z * x) / tail μ (B 0) x ≤ (1 / C₁) * z ^ (-α - ζ) := by
          have hp1 : C₁ * (1 / z) ^ (-α - ζ) * tail μ (B 0) (z * x) ≤ tail μ (B 0) x := by
            have := mul_le_mul_of_nonneg_right hp.1 hFzx_pos.le
            rwa [div_mul_cancel₀ _ hFzx_pos.ne'] at this
          have hinv_pow : (1 / z) ^ (-α - ζ) = (z ^ (-α - ζ))⁻¹ := by
            rw [one_div, Real.inv_rpow hz.le]
          rw [hinv_pow] at hp1
          rw [div_le_iff₀ hFx_pos]
          have hpow_pos : 0 < z ^ (-α - ζ) := Real.rpow_pos_of_pos hz _
          have hmul_c := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ (1 / C₁) * z ^ (-α - ζ))
          have hlhs : (1 / C₁) * z ^ (-α - ζ) * (C₁ * (z ^ (-α - ζ))⁻¹ * tail μ (B 0) (z * x)) =
              tail μ (B 0) (z * x) := by field_simp
          linarith
        have hC_ge : 2 / C₁ ≤ C_lo := le_max_left _ _
        calc μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x
            ≤ (2 * tail μ (B 0) (z * x)) / tail μ (B 0) x := div_le_div_of_nonneg_right h1 hFx_pos.le
          _ = 2 * (tail μ (B 0) (z * x) / tail μ (B 0) x) := by ring
          _ ≤ 2 * ((1 / C₁) * z ^ (-α - ζ)) := mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = (2 / C₁) * z ^ (-α - ζ) := by ring
          _ ≤ C_lo * z ^ (-α - ζ) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hz.le _)
      · push Not at hzx
        have hp := hpot X₀ hX₀_x₀ (x / X₀) ((one_le_div hX₀_pos).mpr hx)
        have hmul_eq : (x / X₀) * X₀ = x := div_mul_cancel₀ x hX₀_pos.ne'
        rw [hmul_eq] at hp
        have hFx_lo : C₁ * (x / X₀) ^ (-α - ζ) * tail μ (B 0) X₀ ≤ tail μ (B 0) x := by
          have := mul_le_mul_of_nonneg_right hp.1 hFX₀_pos.le
          rwa [div_mul_cancel₀ _ hFX₀_pos.ne'] at this
        have hxX_lt : x / X₀ < 1 / z := by
          rw [div_lt_div_iff₀ hX₀_pos hz, one_mul]; linarith
        have hpow_ge : z ^ (α + ζ) ≤ (x / X₀) ^ (-α - ζ) := by
          have h1 : (1 / z) ^ (-α - ζ) ≤ (x / X₀) ^ (-α - ζ) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hx_pos hX₀_pos) hxX_lt.le (by linarith)
          have h2 : (1 / z) ^ (-α - ζ) = z ^ (α + ζ) := by
            rw [one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le]
            congr 1; ring
          rwa [h2] at h1
        have hFx_lo2 : (C₁ * tail μ (B 0) X₀) * z ^ (α + ζ) ≤ tail μ (B 0) x := by
          have := mul_le_mul_of_nonneg_left hpow_ge (mul_pos hC₁ hFX₀_pos).le
          linarith
        have hinv_le : 1 / tail μ (B 0) x ≤ (1 / (C₁ * tail μ (B 0) X₀)) * z ^ (-α - ζ) := by
          rw [div_le_iff₀ hFx_pos]
          have hmul := mul_le_mul_of_nonneg_left hFx_lo2 (by positivity : 0 ≤ (1 / (C₁ * tail μ (B 0) X₀)) * z ^ (-α - ζ))
          have hlhs : (1 / (C₁ * tail μ (B 0) X₀)) * z ^ (-α - ζ) * ((C₁ * tail μ (B 0) X₀) * z ^ (α + ζ)) = 1 := by
            have hpow1 : z ^ (-α - ζ) * z ^ (α + ζ) = 1 := by
              rw [← Real.rpow_add hz, show (-α - ζ) + (α + ζ) = (0 : ℝ) by ring, Real.rpow_zero]
            have hc_ne : C₁ * tail μ (B 0) X₀ ≠ 0 := (mul_pos hC₁ hFX₀_pos).ne'
            calc _ = (1 / (C₁ * tail μ (B 0) X₀) * (C₁ * tail μ (B 0) X₀)) * (z ^ (-α - ζ) * z ^ (α + ζ)) := by ring
              _ = 1 * 1 := by rw [one_div_mul_cancel hc_ne, hpow1]
              _ = 1 := one_mul 1
          linarith
        have hC_ge : 1 / (C₁ * tail μ (B 0) X₀) ≤ C_lo := le_max_right _ _
        calc μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x
            ≤ 1 / tail μ (B 0) x := div_le_div_of_nonneg_right measureReal_le_one hFx_pos.le
          _ ≤ (1 / (C₁ * tail μ (B 0) X₀)) * z ^ (-α - ζ) := hinv_le
          _ ≤ C_lo * z ^ (-α - ζ) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hz.le _)
    · rw [if_neg hz1]
      have hz_ge1 : 1 ≤ z := not_lt.mp hz1
      have hzx_x₁ : x₁ ≤ z * x := hX₀_x₁.trans (hx.trans (le_mul_of_one_le_left hx_pos.le hz_ge1))
      have h1 := hx₁ (z * x) hzx_x₁
      have hp := hpot x (hX₀_x₀.trans hx) z hz_ge1
      calc μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x
          ≤ (2 * tail μ (B 0) (z * x)) / tail μ (B 0) x := div_le_div_of_nonneg_right h1 hFx_pos.le
        _ = 2 * (tail μ (B 0) (z * x) / tail μ (B 0) x) := by ring
        _ ≤ 2 * (C₂ * z ^ (-α + ζ)) := mul_le_mul_of_nonneg_left hp.2 (by norm_num)
        _ = C_hi * z ^ (-α + ζ) := by dsimp only [C_hi]; ring
  -- Apply dominated convergence on Set.Ioi 0
  let F_int : ℝ → ℝ → ℂ := fun x z =>
    hp z * ((μ.real {ω | z * x < netInc k A B 0 ω} / tail μ (B 0) x : ℝ) : ℂ) +
    hm z * ((μ.real {ω | z * x < -(netInc k A B 0 ω)} / tail μ (B 0) x : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun z =>
    2 * (if z < 1 then (u ^ 2 * C_lo) * z ^ (1 - α - ζ) else (2 * |u| * C_hi) * z ^ (-α + ζ))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn bound (Set.Ioc 0 1) volume := by
      have hdom : IntegrableOn (fun z : ℝ => (2 * (u ^ 2 * C_lo)) * z ^ (1 - α - ζ)) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 1 - α - ζ)).1.const_mul _
      refine hdom.congr ?_
      have hmem : ∀ᵐ z ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), z < 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne1 : ∀ᵐ z : ℝ ∂volume, z ≠ 1 := by
          rw [ae_iff]; simp [measure_singleton]
        filter_upwards [hne1] with z hz1 hzIoc
        exact lt_of_le_of_ne hzIoc.2 hz1
      filter_upwards [hmem] with z hz1
      dsimp only [bound]; rw [if_pos hz1]; ring
    have h2 : IntegrableOn bound (Set.Ioi 1) volume := by
      have hdom : IntegrableOn (fun z : ℝ => (2 * (2 * |u| * C_hi)) * z ^ (-α + ζ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -α + ζ < -1) one_pos).const_mul _
      refine hdom.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz1
      dsimp only [bound]; rw [if_neg (not_lt_of_gt hz1)]; ring
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]; exact h1.union h2
  have hF_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (F_int x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hm1 : Measurable (fun z : ℝ => μ.real {ω | z * x < netInc k A B 0 ω}) := by
      by_cases hx : 0 ≤ x
      · exact Antitone.measurable fun z₁ z₂ hle =>
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right hle hx) hω)
      · exact Monotone.measurable fun z₁ z₂ hle =>
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => lt_of_le_of_lt
            (mul_le_mul_of_nonpos_right hle (le_of_not_ge hx)) hω)
    have hm2 : Measurable (fun z : ℝ => μ.real {ω | z * x < -(netInc k A B 0 ω)}) := by
      by_cases hx : 0 ≤ x
      · exact Antitone.measurable fun z₁ z₂ hle =>
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right hle hx) hω)
      · exact Monotone.measurable fun z₁ z₂ hle =>
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => lt_of_le_of_lt
            (mul_le_mul_of_nonpos_right hle (le_of_not_ge hx)) hω)
    exact ((hhp_cont.measurable.mul (Complex.continuous_ofReal.measurable.comp (hm1.div_const _))).add
      (hhm_cont.measurable.mul (Complex.continuous_ofReal.measurable.comp (hm2.div_const _)))).aestronglyMeasurable
  have hF_bound : ∀ᶠ x in atTop, ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F_int x z‖ ≤ bound z := by
    filter_upwards [eventually_ge_atTop X₀] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hx_pos : 0 < x := lt_of_lt_of_le hX₀_pos hx
    have hFx_pos : 0 < tail μ (B 0) x := hx₂ x (((le_max_left x₂ 1).trans (le_max_right _ _)).trans hx)
    have hp_le : μ.real {ω | z * x < netInc k A B 0 ω} ≤ μ.real {ω | z * x < |netInc k A B 0 ω|} :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun ω (hω : z * x < netInc k A B 0 ω) => lt_of_lt_of_le hω (le_abs_self _))
    have hm_le : μ.real {ω | z * x < -(netInc k A B 0 ω)} ≤ μ.real {ω | z * x < |netInc k A B 0 ω|} :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun ω (hω : z * x < -(netInc k A B 0 ω)) => lt_of_lt_of_le hω (neg_le_abs _))
    have hpot_z := hunif_pot x hx z hz
    dsimp only [F_int, bound]
    have htri : ‖hp z * ((μ.real {ω | z * x < netInc k A B 0 ω} / tail μ (B 0) x : ℝ) : ℂ) +
        hm z * ((μ.real {ω | z * x < -(netInc k A B 0 ω)} / tail μ (B 0) x : ℝ) : ℂ)‖ ≤
        (‖hp z‖ + ‖hm z‖) * (μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x) := by
      have h1 := norm_add_le (hp z * ((μ.real {ω | z * x < netInc k A B 0 ω} / tail μ (B 0) x : ℝ) : ℂ))
        (hm z * ((μ.real {ω | z * x < -(netInc k A B 0 ω)} / tail μ (B 0) x : ℝ) : ℂ))
      simp only [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg measureReal_nonneg hFx_pos.le)] at h1
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp_le hFx_pos.le) (norm_nonneg (hp z))
      have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_le hFx_pos.le) (norm_nonneg (hm z))
      linarith
    refine htri.trans ?_
    by_cases hz1 : z < 1
    · rw [if_pos hz1] at hpot_z ⊢
      have hsum_bd : ‖hp z‖ + ‖hm z‖ ≤ 2 * (u ^ 2 * z) := by
        linarith [(hhp_bd z hz.le).trans (min_le_right _ _), (hhm_bd z hz.le).trans (min_le_right _ _)]
      have hpow : z * z ^ (-α - ζ) = z ^ (1 - α - ζ) := by
        rw [← Real.rpow_one_add' hz.le (by linarith : (1 : ℝ) + (-α - ζ) ≠ 0)]
        congr 1; ring
      calc (‖hp z‖ + ‖hm z‖) * (μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x)
          ≤ (2 * (u ^ 2 * z)) * (C_lo * z ^ (-α - ζ)) :=
            mul_le_mul hsum_bd hpot_z (div_nonneg measureReal_nonneg hFx_pos.le) (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hz.le))
        _ = 2 * ((u ^ 2 * C_lo) * (z * z ^ (-α - ζ))) := by ring
        _ = 2 * ((u ^ 2 * C_lo) * z ^ (1 - α - ζ)) := by rw [hpow]
    · rw [if_neg hz1] at hpot_z ⊢
      have hsum_bd : ‖hp z‖ + ‖hm z‖ ≤ 2 * (2 * |u|) := by
        linarith [(hhp_bd z hz.le).trans (min_le_left _ _), (hhm_bd z hz.le).trans (min_le_left _ _)]
      calc (‖hp z‖ + ‖hm z‖) * (μ.real {ω | z * x < |netInc k A B 0 ω|} / tail μ (B 0) x)
          ≤ (2 * (2 * |u|)) * (C_hi * z ^ (-α + ζ)) :=
            mul_le_mul hsum_bd hpot_z (div_nonneg measureReal_nonneg hFx_pos.le) (by positivity)
        _ = 2 * ((2 * |u| * C_hi) * z ^ (-α + ζ)) := by ring
  have hF_lim : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun x => F_int x z) atTop (𝓝 (hp z * ((z ^ (-α) : ℝ) : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hpos_lim : Tendsto (fun x => μ.real {ω | z * x < netInc k A B 0 ω} / tail μ (B 0) x)
        atTop (𝓝 (z ^ (-α))) := by
      have h1 := (net_tail_equiv hα1 hQ hF).2.comp (tendsto_id.const_mul_atTop hz)
      have h2 := regularServiceTail_ratio hF hz
      have hmul := h1.mul h2
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [(tendsto_id.const_mul_atTop hz).eventually (regularServiceTail_pos hF)] with x hFzx
      exact div_mul_div_cancel₀ hFzx.ne'
    have hneg_lim : Tendsto (fun x => μ.real {ω | z * x < -(netInc k A B 0 ω)} / tail μ (B 0) x)
        atTop (𝓝 0) := by
      have h1 := (net_neg_tail_littleO hk hα1 hQ hF hlight).comp (tendsto_id.const_mul_atTop hz)
      have h2 := regularServiceTail_ratio hF hz
      have hmul := h1.mul h2
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [(tendsto_id.const_mul_atTop hz).eventually (regularServiceTail_pos hF)] with x hFzx
      have heq_set : {ω | z * x < -(netInc k A B 0 ω)} = {ω | netInc k A B 0 ω < -(z * x)} := by
        ext ω; simp only [Set.mem_setOf_eq]; exact ⟨fun h => by linarith, fun h => by linarith⟩
      rw [heq_set]
      exact div_mul_div_cancel₀ hFzx.ne'
    have hc1 := (Complex.continuous_ofReal.tendsto _).comp hpos_lim
    have hc2 := (Complex.continuous_ofReal.tendsto _).comp hneg_lim
    simpa [F_int] using (hc1.const_mul (hp z)).add (hc2.const_mul (hm z))
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  rw [integral_charExp_ibp hα1 hα2 u] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
  have hT_eq : critTime μ A B α k x = 1 / tail μ (B 0) x := by unfold critTime T; simp [hα2]
  rw [hT_eq, hfubini x hx, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  dsimp only [F_int]
  push_cast; field_simp

/-- Unified 1D characteristic-function convergence along `m i / T(x i) → c ≥ 0` for all `α > 1`. -/
theorem block_sum_charFun_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    {x : ℕ → ℝ} {m : ℕ → ℕ} {c : ℝ}
    (hx : Tendsto x atTop atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 c))
    (u : ℝ) :
    Tendsto (fun i =>
        ∫ ω, Complex.exp (((u * (∑ j ∈ Finset.range (m i), netInc k A B (j : ℤ) ω) / x i : ℝ) : ℂ) * Complex.I) ∂μ)
      atTop (𝓝 (Complex.exp ((c : ℂ) * characteristicExponent α u))) := by
  have h1d : Tendsto (fun y : ℝ =>
      (critTime μ A B α k y : ℂ) *
        ((∫ ω, Complex.exp (((u * netInc k A B 0 ω / y : ℝ) : ℂ) * Complex.I) ∂μ) - 1))
      atTop (𝓝 (characteristicExponent α u)) := by
    by_cases hα2 : α < 2
    · exact scaled_charFun_sub_one_tendsto_stable hk hα hα2 hQ hF hlight u
    · exact scaled_charFun_sub_one_tendsto_gaussian hk (not_lt.mp hα2) hQ hF hlight u
  let z : ℕ → ℂ := fun i => ∫ ω, Complex.exp (((u * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ
  have hz_norm : ∀ i, ‖z i‖ ≤ 1 := fun i => by
    dsimp only [z]
    calc ‖∫ ω, Complex.exp (((u * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ‖
        ≤ ∫ ω, ‖Complex.exp (((u * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = 1 := by simp_rw [Complex.norm_exp_ofReal_mul_I]; simp
  have hT_atTop : Tendsto (fun y => critTime μ A B α k y) atTop atTop := by
    have hside := challenge_side_conditions hk hα hQ hF hlight
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hside] with y hy
    unfold critTime
    exact hy.2.2.le
  have hT_pos_ev : ∀ᶠ i in atTop, 0 < critTime μ A B α k (x i) :=
    (hT_atTop.comp hx).eventually (eventually_gt_atTop 0)
  have hmul : Tendsto (fun i => (m i : ℂ) * (z i - 1)) atTop (𝓝 ((c : ℂ) * characteristicExponent α u)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto c).comp hm).mul (h1d.comp hx)
    refine h1.congr' ?_
    filter_upwards [hT_pos_ev] with i hTi
    have hTi_ne : (critTime μ A B α k (x i) : ℂ) ≠ 0 := by exact_mod_cast hTi.ne'
    dsimp only [Function.comp_def, z]
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ hTi_ne]
  have hz_one : Tendsto z atTop (𝓝 1) := by
    have hinv : Tendsto (fun i => ((critTime μ A B α k (x i))⁻¹ : ℂ)) atTop (𝓝 0) := by
      have hr : Tendsto (fun i => (critTime μ A B α k (x i))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hT_atTop.comp hx)
      simpa [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hr
    have hsub0 : Tendsto (fun i => z i - 1) atTop (𝓝 0) := by
      have hprod := (h1d.comp hx).mul hinv
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hT_pos_ev] with i hTi
      have hTi_ne : (critTime μ A B α k (x i) : ℂ) ≠ 0 := by exact_mod_cast hTi.ne'
      dsimp only [Function.comp_def, z]
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hTi_ne, one_mul]
    simpa using hsub0.add (tendsto_const_nhds (x := (1 : ℂ)))
  have hpow := tendsto_pow_of_mul_sub_one hz_norm hmul hz_one
  refine hpow.congr fun i => ?_
  -- Express E[exp(i u (∑_{j < m i} X_j) / x i)] = (z i) ^ (m i) by i.i.d. factorization!
  let f : Fin (m i) → Ω → ℂ := fun j ω =>
    Complex.exp (((u * netInc k A B (j.1 : ℤ) ω / x i : ℝ) : ℂ) * Complex.I)
  have hf_meas : ∀ j : Fin (m i), Measurable (f j) := fun j =>
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_netInc hQ.measurableA hQ.measurableB (j.1 : ℤ))).div_const (x i))).mul
      measurable_const).cexp
  have hf_ind : iIndepFun f μ := by
    have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun j : Fin (m i) => (j.1 : ℤ))
      (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
    let g_c : ℝ × ℝ → ℂ := fun ab =>
      Complex.exp (((u * (ab.2 - (k : ℝ) * ab.1) / x i : ℝ) : ℂ) * Complex.I)
    have hg_m : Measurable g_c :=
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (measurable_snd.sub (measurable_const.mul measurable_fst))).div_const (x i))).mul
        measurable_const).cexp
    simpa [Function.comp_def, f, g_c, netInc] using hpairs.comp (fun _ => g_c) (fun _ => hg_m)
  have hprod_eq : ∀ ω, Complex.exp (((u * (∑ j ∈ Finset.range (m i), netInc k A B (j : ℤ) ω) / x i : ℝ) : ℂ) * Complex.I) =
      ∏ j : Fin (m i), f j ω := fun ω => by
    dsimp only [f]
    rw [← Complex.exp_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun t => (((u * netInc k A B (t : ℤ) ω / x i : ℝ) : ℂ) * Complex.I)) (m i),
      ← Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    push_cast; rfl
  have hsame : ∀ j : Fin (m i), ∫ ω, f j ω ∂μ = z i := fun j => by
    have hindj := hQ.independent.indepFun (show (Sum.inl (j.1 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (j.1 : ℤ) by simp)
    have hind0 := hQ.independent.indepFun (show (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (0 : ℤ) by simp)
    have hm1 := (indepFun_iff_map_prod_eq_prod_map_map
      (hQ.measurableA (j.1 : ℤ)).aemeasurable (hQ.measurableB (j.1 : ℤ)).aemeasurable).mp hindj
    have hm0 := (indepFun_iff_map_prod_eq_prod_map_map
      (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hind0
    have hpair : IdentDistrib (fun ω => (A (j.1 : ℤ) ω, B (j.1 : ℤ) ω))
        (fun ω => (A 0 ω, B 0 ω)) μ μ :=
      ⟨((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
       ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable,
       by rw [hm1, hm0, hQ.sameA _, hQ.sameB _]⟩
    let g_c : ℝ × ℝ → ℂ := fun ab =>
      Complex.exp (((u * (ab.2 - (k : ℝ) * ab.1) / x i : ℝ) : ℂ) * Complex.I)
    have hg_m : Measurable g_c :=
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (measurable_snd.sub (measurable_const.mul measurable_fst))).div_const (x i))).mul
        measurable_const).cexp
    exact (hpair.comp hg_m).integral_eq
  symm
  simp_rw [hprod_eq]
  rw [iIndepFun_integral_finset_prod_complex hf_ind hf_meas (fun j ω => by dsimp only [f]; rw [Complex.norm_exp_ofReal_mul_I]) Finset.univ]
  simp [hsame]

/-- Scaling identity for `characteristicExponent`:
    `characteristicExponent α (t ^ (1 / min α 2) * u) = t * characteristicExponent α u` for `t > 0`. -/
lemma characteristicExponent_scale {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (u : ℝ) :
    characteristicExponent α (t ^ (1 / min α 2) * u) = (t : ℂ) * characteristicExponent α u := by
  unfold characteristicExponent
  by_cases hα2 : α < 2
  · simp only [if_pos hα2, min_eq_left hα2.le]
    set c : ℝ := t ^ (1 / α)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
    have hc_pow : c ^ α = t := by
      dsimp only [c]
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel (by linarith : α ≠ 0), Real.rpow_one]
    -- Change of variable y = c * z on Set.Ioi 0
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ => ((α * y ^ (-α - 1) : ℝ) : ℂ) *
        (Complex.exp (((u * y : ℝ) : ℂ) * Complex.I) - 1 - ((u * y : ℝ) : ℂ) * Complex.I))
      (0 : ℝ) hc_pos
    simp only [mul_zero] at hsub
    have hpt : ∀ z ∈ Set.Ioi (0 : ℝ),
        ((α * z ^ (-α - 1) : ℝ) : ℂ) *
          (Complex.exp (((c * u * z : ℝ) : ℂ) * Complex.I) - 1 - ((c * u * z : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) * (c : ℂ) *
          (((α * (c * z) ^ (-α - 1) : ℝ) : ℂ) *
            (Complex.exp (((u * (c * z) : ℝ) : ℂ) * Complex.I) - 1 - ((u * (c * z) : ℝ) : ℂ) * Complex.I)) := by
      intro z hz
      have hpow : (c * z) ^ (-α - 1) = c ^ (-α - 1) * z ^ (-α - 1) :=
        Real.mul_rpow hc_pos.le (Set.mem_Ioi.mp hz).le
      have hc_cancel : t * c * c ^ (-α - 1) = 1 := by
        rw [← hc_pow, ← Real.rpow_add_one hc_pos.ne', ← Real.rpow_add hc_pos,
          show α + 1 + (-α - 1) = (0 : ℝ) by ring, Real.rpow_zero]
      have hmul_u : c * u * z = u * (c * z) := by ring
      rw [hmul_u, hpow]
      have hcoef : ((α * z ^ (-α - 1) : ℝ) : ℂ) =
          (t : ℂ) * (c : ℂ) * ((α * (c ^ (-α - 1) * z ^ (-α - 1)) : ℝ) : ℂ) := by
        push_cast
        have : (t : ℂ) * (c : ℂ) * ((c ^ (-α - 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hc_cancel
        linear_combination (α : ℂ) * ((z ^ (-α - 1) : ℝ) : ℂ) * this.symm
      rw [hcoef]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    -- hsub says ∫ z in Ioi 0, f (c * z) = c⁻¹ • ∫ y in Ioi 0, f y
    rw [hsub, Complex.real_smul]
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    rw [Complex.ofReal_inv, ← mul_assoc, ← mul_assoc, mul_assoc (t : ℂ), mul_inv_cancel₀ hc_ne, mul_one]
  · simp only [if_neg hα2, min_eq_right (not_lt.mp hα2)]
    have hreal : -((t ^ (1 / (2 : ℝ)) * u) ^ (2 : ℕ)) / 2 = t * (-(u ^ (2 : ℕ)) / 2) := by
      have hsq : (t ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
      rw [mul_pow, hsq]; ring
    exact_mod_cast hreal

end OneDimCharFunLimit

section DyadicMaxWeakLimit

/-- Maximum of prefix sums of a finite vector in `EuclideanSpace ℝ (Fin M)`. -/
def vecPrefixMax (M : ℕ) (v : EuclideanSpace ℝ (Fin M)) : ℝ :=
  Finset.sup' (Finset.range (M + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M))
    (fun r => ∑ j : Fin M, if j.1 < r then v j else 0)

lemma continuous_vecPrefixMax (M : ℕ) : Continuous (vecPrefixMax M) := by
  unfold vecPrefixMax
  have h1 : ∀ s : Finset ℕ, (hs : s.Nonempty) →
      Continuous (fun v : EuclideanSpace ℝ (Fin M) =>
        s.sup' hs (fun r => ∑ j : Fin M, if j.1 < r then v j else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · have hstep : (fun v : EuclideanSpace ℝ (Fin M) =>
            (insert a s).sup' (Finset.insert_nonempty a s) (fun r => ∑ j : Fin M, if j.1 < r then v j else 0)) =
            fun v => max (∑ j : Fin M, if j.1 < a then v j else 0)
              (s.sup' hs (fun r => ∑ j : Fin M, if j.1 < r then v j else 0)) := by
          ext v; exact Finset.sup'_insert hs _
        rw [hstep]
        refine Continuous.max ?_ (ih hs)
        exact continuous_finsetSum Finset.univ fun j _ => by
          by_cases hja : j.1 < a
          · simp only [hja, ↓reduceIte]; exact (EuclideanSpace.proj j).continuous
          · simp only [hja, ↓reduceIte]; exact continuous_const
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_eq
        have hstep : (fun v : EuclideanSpace ℝ (Fin M) =>
            (insert a (∅ : Finset ℕ)).sup' (Finset.insert_nonempty a ∅)
              (fun r => ∑ j : Fin M, if j.1 < r then v j else 0)) =
            fun v => ∑ j : Fin M, if j.1 < a then v j else 0 := by
          ext v; exact Finset.sup'_singleton _
        rw [hstep]
        exact continuous_finsetSum Finset.univ fun j _ => by
          by_cases hja : j.1 < a
          · simp only [hja, ↓reduceIte]; exact (EuclideanSpace.proj j).continuous
          · simp only [hja, ↓reduceIte]; exact continuous_const
  exact h1 _ _

/-- Dyadic grid prefix maximum of forward net increments over `N` steps scaled by `1 / x`. -/
def dyadicPrefixMax (k m N : ℕ) (x : ℝ) {Ω : Type*} (A B : ℤ → Ω → ℝ) (ω : Ω) : ℝ :=
  let M : ℕ := 2 ^ m
  vecPrefixMax M (WithLp.toLp 2 fun j : Fin M =>
    (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x)

lemma measurable_dyadicPrefixMax {Ω : Type*} [MeasurableSpace Ω] {A B : ℤ → Ω → ℝ}
    (hA : ∀ i : ℤ, Measurable (A i)) (hB : ∀ i : ℤ, Measurable (B i)) (k m N : ℕ) (x : ℝ) :
    Measurable (dyadicPrefixMax k m N x A B) := by
  unfold dyadicPrefixMax
  exact (continuous_vecPrefixMax (2 ^ m)).measurable.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin (2 ^ m) => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun j =>
        (Finset.measurable_sum (Finset.Ico (j.1 * N / 2 ^ m) ((j.1 + 1) * N / 2 ^ m)) fun a _ =>
          measurable_netInc hA hB (a : ℤ)).div_const x))

set_option maxHeartbeats 500000 in
/-- Joint weak convergence of the `2^m` dyadic block sums and their prefix maximum
    (`paper/critical.tex`, Subsection 2.3). -/
theorem dyadicPrefixMax_weak_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α t : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (ht : 0 < t)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hCrit : CriticalLaw α ν)
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t)) :
    letI : IsProbabilityMeasure ν := hCrit.1
    let μ_seq : ℕ → ProbabilityMeasure ℝ := fun i =>
      ⟨μ.map (dyadicPrefixMax k m (N i) (x i) A B),
       Measure.isProbabilityMeasure_map
         (measurable_dyadicPrefixMax hQ.measurableA hQ.measurableB k m (N i) (x i)).aemeasurable⟩
    let μ_lim : ProbabilityMeasure ℝ :=
      ⟨ν.map (fun f : Path => t ^ (1 / min α 2) * dyadicMax m f),
       Measure.isProbabilityMeasure_map (measurable_const.mul (dyadicMax_measurable m)).aemeasurable⟩
    Tendsto μ_seq atTop (𝓝 μ_lim) := by
  letI : IsProbabilityMeasure ν := hCrit.1
  set M : ℕ := 2 ^ m
  have hM_pos : 0 < M := Nat.two_pow_pos m
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- Vector maps into E = EuclideanSpace ℝ (Fin M)
  let V_seq : ℕ → Ω → EuclideanSpace ℝ (Fin M) := fun i ω =>
    WithLp.toLp 2 fun j : Fin M =>
      (∑ a ∈ Finset.Ico (j.1 * N i / M) ((j.1 + 1) * N i / M), netInc k A B (a : ℤ) ω) / x i
  let V_lim : Path → EuclideanSpace ℝ (Fin M) := fun f =>
    WithLp.toLp 2 fun j : Fin M =>
      t ^ (1 / min α 2) * (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1))
  have hV_seq_m : ∀ i, Measurable (V_seq i) := fun i =>
    (PiLp.continuous_toLp 2 (fun _ : Fin M => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun j =>
        (Finset.measurable_sum (Finset.Ico (j.1 * N i / M) ((j.1 + 1) * N i / M)) fun a _ =>
          measurable_netInc hQ.measurableA hQ.measurableB (a : ℤ)).div_const (x i))
  have hV_lim_m : Measurable V_lim :=
    (PiLp.continuous_toLp 2 (fun _ : Fin M => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun j =>
        measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  let P_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin M)) := fun i =>
    ⟨μ.map (V_seq i), Measure.isProbabilityMeasure_map (hV_seq_m i).aemeasurable⟩
  let P_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin M)) :=
    ⟨ν.map V_lim, Measure.isProbabilityMeasure_map hV_lim_m.aemeasurable⟩
  -- Pointwise convergence of characteristic functions on EuclideanSpace ℝ (Fin M)
  have hchar_lim : ∀ v : EuclideanSpace ℝ (Fin M),
      Tendsto (fun i => charFun (P_seq i : Measure (EuclideanSpace ℝ (Fin M))) v)
        atTop (𝓝 (charFun (P_lim : Measure (EuclideanSpace ℝ (Fin M))) v)) := by
    intro v
    -- Compute charFun (P_lim) v = ∏ j : Fin M, exp ((t / M) * characteristicExponent α (v j))
    have hlim_cf : charFun (P_lim : Measure (EuclideanSpace ℝ (Fin M))) v =
        ∏ j : Fin M, Complex.exp (((t / (M : ℝ) : ℝ) : ℂ) * characteristicExponent α (v j)) := by
      rw [charFun_apply]
      have hcont_cf : Continuous (fun y : EuclideanSpace ℝ (Fin M) => Complex.exp ((inner ℝ y v : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const).cexp
      change ∫ x, Complex.exp ((inner ℝ x v : ℂ) * Complex.I) ∂(ν.map V_lim) = _
      rw [integral_map hV_lim_m.aemeasurable hcont_cf.aestronglyMeasurable]
      have hgrid_strict : StrictMono (fun r : Fin (M + 1) => dyadicGrid m r.1) := by
        intro a b hab
        unfold dyadicGrid
        exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)
      have hind_inc := hCrit.2.2.2 M (fun r : Fin (M + 1) => dyadicGrid m r.1) hgrid_strict (by simp [dyadicGrid])
      let g_lim : Fin M → Path → ℂ := fun j f =>
        Complex.exp (((v j * (t ^ (1 / min α 2) * (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1))) : ℝ) : ℂ) * Complex.I)
      have hg_ind : iIndepFun g_lim ν :=
        hind_inc.comp (fun j y => Complex.exp (((v j * (t ^ (1 / min α 2) * y) : ℝ) : ℂ) * Complex.I))
          (fun j => ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul (measurable_const.mul measurable_id))).mul measurable_const).cexp)
      have hg_meas : ∀ j : Fin M, Measurable (g_lim j) := fun j =>
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_const.mul
            ((measurable_pi_apply (dyadicGrid m (j.1 + 1))).sub (measurable_pi_apply (dyadicGrid m j.1)))))).mul
          measurable_const).cexp
      have hpt : ∀ f : Path, Complex.exp ((inner ℝ (V_lim f) v : ℂ) * Complex.I) = ∏ j : Fin M, g_lim j f := fun f => by
        rw [← Complex.exp_sum]
        congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, V_lim, ← Finset.sum_mul]
        congr 1; push_cast
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hpt]
      rw [iIndepFun_integral_finset_prod_complex hg_ind hg_meas
        (fun j f => by dsimp only [g_lim]; rw [Complex.norm_exp_ofReal_mul_I]) Finset.univ]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hcf_j := hCrit.2.2.1 (dyadicGrid m j.1) (dyadicGrid m (j.1 + 1))
        (by unfold dyadicGrid; positivity)
        (by unfold dyadicGrid; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) (by positivity))
        (t ^ (1 / min α 2) * v j)
      have hpt_j : ∀ f : Path, g_lim j f =
          Complex.exp ((((t ^ (1 / min α 2) * v j) * (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) : ℝ) : ℂ) * Complex.I) :=
        fun f => by dsimp only [g_lim]; congr 2; congr 1; ring
      simp_rw [hpt_j]
      rw [hcf_j, characteristicExponent_scale hα ht (v j)]
      congr 1
      have hdiff : ((dyadicGrid m (j.1 + 1) - dyadicGrid m j.1 : ℚ) : ℝ) = 1 / (M : ℝ) := by
        unfold dyadicGrid
        push_cast [M]
        rw [← sub_div, add_sub_cancel_left]
      rw [hdiff]; push_cast; ring
    rw [hlim_cf]
    -- Compute charFun (P_seq i) v = ∏ j : Fin M, E[exp(i (v j) * ∑_{r < L_j} X_r / x_i)]
    have hseq_cf : ∀ i, charFun (P_seq i : Measure (EuclideanSpace ℝ (Fin M))) v =
        ∏ j : Fin M, ∫ ω, Complex.exp (((v j * (∑ a ∈ Finset.range ((j.1 + 1) * N i / M - j.1 * N i / M),
            netInc k A B (a : ℤ) ω) / x i : ℝ) : ℂ) * Complex.I) ∂μ := fun i => by
      rw [charFun_apply]
      have hcont_cf : Continuous (fun y : EuclideanSpace ℝ (Fin M) => Complex.exp ((inner ℝ y v : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const).cexp
      change ∫ x, Complex.exp ((inner ℝ x v : ℂ) * Complex.I) ∂(μ.map (V_seq i)) = _
      rw [integral_map (hV_seq_m i).aemeasurable hcont_cf.aestronglyMeasurable]
      -- Each block j corresponds to Finset.Ico (j.1 * N i / M) ((j.1 + 1) * N i / M), pairwise disjoint in range (N i)
      let I_blk : Fin M → Finset ℕ := fun j => Finset.Ico (j.1 * N i / M) ((j.1 + 1) * N i / M)
      have hI_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) I_blk := by
        intro j₁ _ j₂ _ hne
        change Disjoint (I_blk j₁) (I_blk j₂)
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        simp only [I_blk, Finset.mem_Ico] at ha₁ ha₂
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : (j₁.1 + 1) * N i / M ≤ j₂.1 * N i / M :=
            Nat.div_le_div_right (Nat.mul_le_mul_right (N i) hlt)
          omega
        · have hle : (j₂.1 + 1) * N i / M ≤ j₁.1 * N i / M :=
            Nat.div_le_div_right (Nat.mul_le_mul_right (N i) hgt)
          omega
      have hI_union : Finset.univ.biUnion I_blk = Finset.range (N i) := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I_blk, Finset.mem_Ico, Finset.mem_range]
        constructor
        · rintro ⟨j, _, hlt⟩
          have hle : (j.1 + 1) * N i / M ≤ N i := by
            calc (j.1 + 1) * N i / M ≤ M * N i / M := Nat.div_le_div_right (Nat.mul_le_mul_right (N i) j.2)
              _ = N i := Nat.mul_div_cancel_left (N i) hM_pos
          omega
        · intro ha
          have haux : ∀ r ≤ M, a < r * N i / M → ∃ j : Fin M, j.1 * N i / M ≤ a ∧ a < (j.1 + 1) * N i / M := by
            intro r
            induction r with
            | zero => intro _ h; simp at h
            | succ s ih =>
              intro hs hlt
              by_cases hlt_s : a < s * N i / M
              · exact ih (Nat.le_of_succ_le hs) hlt_s
              · exact ⟨⟨s, hs⟩, Nat.le_of_not_lt hlt_s, hlt⟩
          exact haux M le_rfl (by rwa [Nat.mul_div_cancel_left (N i) hM_pos])
      -- Coefficient u_of a = v j for the unique j with a ∈ I_blk j
      let u_of : ℕ → ℝ := fun a => ∑ j : Fin M, if a ∈ I_blk j then v j else 0
      have hu_on : ∀ (j : Fin M) (a : ℕ), a ∈ I_blk j → u_of a = v j := fun j a ha => by
        dsimp only [u_of]
        rw [Finset.sum_eq_single j]
        · rw [if_pos ha]
        · intro j' _ hne
          have hnot : a ∉ I_blk j' := fun ha' =>
            Finset.disjoint_left.mp (hI_disj (Finset.mem_univ j) (Finset.mem_univ j') hne.symm) ha ha'
          rw [if_neg hnot]
        · intro h; exact absurd (Finset.mem_univ j) h
      -- Express integrand as ∏ a : Fin (N i), exp(i * u_of a * X_a / x_i)
      let f_a : Fin (N i) → Ω → ℂ := fun a ω =>
        Complex.exp (((u_of a.1 * netInc k A B (a.1 : ℤ) ω / x i : ℝ) : ℂ) * Complex.I)
      have hf_meas : ∀ a : Fin (N i), Measurable (f_a a) := fun a =>
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul (measurable_netInc hQ.measurableA hQ.measurableB (a.1 : ℤ))).div_const (x i))).mul
          measurable_const).cexp
      have hf_ind : iIndepFun f_a μ := by
        have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun a : Fin (N i) => (a.1 : ℤ))
          (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
        refine (hpairs.comp
          (fun a ab => Complex.exp (((u_of a.1 * (ab.2 - (k : ℝ) * ab.1) / x i : ℝ) : ℂ) * Complex.I))
          (fun a => ((Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul (measurable_snd.sub (measurable_const.mul measurable_fst))).div_const (x i))).mul
            measurable_const).cexp)).congr fun a => ae_of_all _ fun ω => rfl
      have hpt : ∀ ω, Complex.exp ((inner ℝ (V_seq i ω) v : ℂ) * Complex.I) = ∏ a : Fin (N i), f_a a ω := fun ω => by
        rw [← Complex.exp_sum]
        congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, V_seq, ← Finset.sum_mul]
        congr 1
        have hsum_eq : (∑ j : Fin M, v j * ((∑ a ∈ I_blk j, netInc k A B (a : ℤ) ω) / x i)) =
            ∑ a ∈ Finset.range (N i), u_of a * netInc k A B (a : ℤ) ω / x i := by
          rw [← hI_union, Finset.sum_biUnion hI_disj]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun a ha => by rw [hu_on j a ha]
        rw [hsum_eq]
        have hfin : (∑ a ∈ Finset.range (N i), u_of a * netInc k A B (a : ℤ) ω / x i) =
            ∑ a : Fin (N i), u_of a.1 * netInc k A B (a.1 : ℤ) ω / x i := by
          rw [Fin.sum_univ_eq_sum_range (fun a => u_of a * netInc k A B (a : ℤ) ω / x i) (N i)]
        rw [hfin]; push_cast; rfl
      simp_rw [hpt]
      rw [iIndepFun_integral_finset_prod_complex hf_ind hf_meas
        (fun a ω => by dsimp only [f_a]; rw [Complex.norm_exp_ofReal_mul_I]) Finset.univ]
      have hX_id : ∀ z : ℤ, IdentDistrib (netInc k A B z) (netInc k A B 0) μ μ := fun z => by
        have hi1 := hQ.independent.indepFun (show (Sum.inl z : ℤ ⊕ ℤ) ≠ Sum.inr z by simp)
        have hi2 := hQ.independent.indepFun (show (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (0 : ℤ) by simp)
        have hpair : IdentDistrib (fun ω => (A z ω, B z ω)) (fun ω => (A 0 ω, B 0 ω)) μ μ :=
          ⟨((hQ.measurableA z).prodMk (hQ.measurableB z)).aemeasurable,
           ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable, by
            rw [(indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA z).aemeasurable (hQ.measurableB z).aemeasurable).mp hi1,
                (indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hi2,
                hQ.sameA z, hQ.sameB z]⟩
        exact hpair.comp (measurable_snd.sub (measurable_const.mul measurable_fst))
      -- Convert ∏ a : Fin (N i), E[f_a] to ∏ j : Fin M, E[exp(i * v j * X_0 / x_i)] ^ L_j
      have hprod_split : (∏ a : Fin (N i), ∫ ω, f_a a ω ∂μ) =
          ∏ j : Fin M, (∫ ω, Complex.exp (((v j * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ) ^
            ((j.1 + 1) * N i / M - j.1 * N i / M) := by
        have hfin : (∏ a : Fin (N i), ∫ ω, f_a a ω ∂μ) =
            ∏ a ∈ Finset.range (N i), ∫ ω, Complex.exp (((u_of a * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ := by
          rw [← Fin.prod_univ_eq_prod_range (fun a => ∫ ω, Complex.exp (((u_of a * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ) (N i)]
          refine Finset.prod_congr rfl fun a _ => ?_
          exact ((hX_id (a.1 : ℤ)).comp (((Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul measurable_id).div_const (x i))).mul measurable_const).cexp)).integral_eq
        rw [hfin, ← hI_union, Finset.prod_biUnion hI_disj]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hcongr : (∏ a ∈ I_blk j, ∫ ω, Complex.exp (((u_of a * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ) =
            ∏ _a ∈ I_blk j, ∫ ω, Complex.exp (((v j * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ :=
          Finset.prod_congr rfl fun a ha => by rw [hu_on j a ha]
        rw [hcongr, Finset.prod_const]
        congr 1
        dsimp only [I_blk]; exact Nat.card_Ico _ _
      rw [hprod_split]
      -- Identify each power with E[exp(i * v j * (∑_{r < L_j} X_r) / x_i)]
      refine Finset.prod_congr rfl fun j _ => ?_
      symm
      set L_j : ℕ := (j.1 + 1) * N i / M - j.1 * N i / M
      let g_r : Fin L_j → Ω → ℂ := fun r ω =>
        Complex.exp (((v j * netInc k A B (r.1 : ℤ) ω / x i : ℝ) : ℂ) * Complex.I)
      have hgr_meas : ∀ r : Fin L_j, Measurable (g_r r) := fun r =>
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul (measurable_netInc hQ.measurableA hQ.measurableB (r.1 : ℤ))).div_const (x i))).mul
          measurable_const).cexp
      have hgr_ind : iIndepFun g_r μ := by
        have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun r : Fin L_j => (r.1 : ℤ))
          (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
        refine (hpairs.comp
          (fun _ ab => Complex.exp (((v j * (ab.2 - (k : ℝ) * ab.1) / x i : ℝ) : ℂ) * Complex.I))
          (fun _ => ((Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul (measurable_snd.sub (measurable_const.mul measurable_fst))).div_const (x i))).mul
            measurable_const).cexp)).congr fun r => ae_of_all _ fun ω => rfl
      have hgr_pt : ∀ ω, Complex.exp (((v j * (∑ a ∈ Finset.range L_j, netInc k A B (a : ℤ) ω) / x i : ℝ) : ℂ) * Complex.I) =
          ∏ r : Fin L_j, g_r r ω := fun ω => by
        rw [← Complex.exp_sum]
        congr 1
        dsimp only [g_r]
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun a => (((v j * netInc k A B (a : ℤ) ω / x i : ℝ) : ℂ))) L_j]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]; push_cast; rfl
      simp_rw [hgr_pt]
      rw [iIndepFun_integral_finset_prod_complex hgr_ind hgr_meas
        (fun r ω => by dsimp only [g_r]; rw [Complex.norm_exp_ofReal_mul_I]) Finset.univ]
      have hgr_id : ∀ r : Fin L_j, ∫ ω, g_r r ω ∂μ =
          ∫ ω, Complex.exp (((v j * netInc k A B 0 ω / x i : ℝ) : ℂ) * Complex.I) ∂μ := fun r =>
        ((hX_id (r.1 : ℤ)).comp (((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul measurable_id).div_const (x i))).mul measurable_const).cexp)).integral_eq
      simp_rw [hgr_id, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hseq_cf]
    refine tendsto_finsetProd Finset.univ fun j _ => ?_
    -- Show block length ((j+1)*N i / M - j*N i / M) / T(x i) → t / M
    have hblk_lim : Tendsto (fun i =>
        (((j.1 + 1) * N i / M - j.1 * N i / M : ℕ) : ℝ) / critTime μ A B α k (x i))
        atTop (𝓝 (t / (M : ℝ))) := by
      have hT_atTop : Tendsto (fun i => critTime μ A B α k (x i)) atTop atTop :=
        (tendsto_atTop_mono' atTop (by filter_upwards [challenge_side_conditions hk hα hQ hF hlight] with y hy using hy.2.2.le)
          tendsto_id).comp hx
      have hinvT : Tendsto (fun i => 2 / critTime μ A B α k (x i)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hT_atTop
      have hmid : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i) / (M : ℝ)) atTop (𝓝 (t / (M : ℝ))) :=
        hN.div_const (M : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hmid.sub hinvT |>.trans (by simp))
        (hmid.add hinvT |>.trans (by simp)) ?_ ?_
      · filter_upwards [hT_atTop.eventually (eventually_gt_atTop 0)] with i hTi
        have ha_le : j.1 * N i / M ≤ (j.1 + 1) * N i / M :=
          Nat.div_le_div_right (Nat.mul_le_mul_right (N i) (Nat.le_succ j.1))
        have hcast : (((j.1 + 1) * N i / M - j.1 * N i / M : ℕ) : ℝ) =
            (((j.1 + 1) * N i / M : ℕ) : ℝ) - ((j.1 * N i / M : ℕ) : ℝ) := Nat.cast_sub ha_le
        have h1 : (((j.1 + 1) * N i : ℕ) : ℝ) / (M : ℝ) - 1 ≤ (((j.1 + 1) * N i / M : ℕ) : ℝ) := by
          have hmod := Nat.div_add_mod ((j.1 + 1) * N i) M
          have hlt : ((((j.1 + 1) * N i) % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast Nat.mod_lt _ hM_pos
          have hcast2 : (M : ℝ) * (((j.1 + 1) * N i / M : ℕ) : ℝ) + ((((j.1 + 1) * N i) % M : ℕ) : ℝ) =
              (((j.1 + 1) * N i : ℕ) : ℝ) := by exact_mod_cast hmod
          rw [sub_le_iff_le_add, div_le_iff₀ hM_real_pos]; linarith
        have h2 : ((j.1 * N i / M : ℕ) : ℝ) ≤ ((j.1 * N i : ℕ) : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hM_real_pos]
          have : j.1 * N i / M * M ≤ j.1 * N i := Nat.div_mul_le_self _ _
          exact_mod_cast this
        have hdiff_ge : (N i : ℝ) / (M : ℝ) - 2 ≤ (((j.1 + 1) * N i / M - j.1 * N i / M : ℕ) : ℝ) := by
          rw [hcast]
          have hnum : (((j.1 + 1) * N i : ℕ) : ℝ) / (M : ℝ) - ((j.1 * N i : ℕ) : ℝ) / (M : ℝ) =
              (N i : ℝ) / (M : ℝ) := by push_cast; ring
          linarith
        have hdiv := div_le_div_of_nonneg_right hdiff_ge hTi.le
        calc (N i : ℝ) / critTime μ A B α k (x i) / (M : ℝ) - 2 / critTime μ A B α k (x i)
            = ((N i : ℝ) / (M : ℝ) - 2) / critTime μ A B α k (x i) := by ring
          _ ≤ _ := hdiv
      · filter_upwards [hT_atTop.eventually (eventually_gt_atTop 0)] with i hTi
        have ha_le : j.1 * N i / M ≤ (j.1 + 1) * N i / M :=
          Nat.div_le_div_right (Nat.mul_le_mul_right (N i) (Nat.le_succ j.1))
        have hcast : (((j.1 + 1) * N i / M - j.1 * N i / M : ℕ) : ℝ) =
            (((j.1 + 1) * N i / M : ℕ) : ℝ) - ((j.1 * N i / M : ℕ) : ℝ) := Nat.cast_sub ha_le
        have h1 : (((j.1 + 1) * N i / M : ℕ) : ℝ) ≤ (((j.1 + 1) * N i : ℕ) : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hM_real_pos]
          have : (j.1 + 1) * N i / M * M ≤ (j.1 + 1) * N i := Nat.div_mul_le_self _ _
          exact_mod_cast this
        have h2 : ((j.1 * N i : ℕ) : ℝ) / (M : ℝ) - 1 ≤ ((j.1 * N i / M : ℕ) : ℝ) := by
          have hmod := Nat.div_add_mod (j.1 * N i) M
          have hlt : (((j.1 * N i) % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast Nat.mod_lt _ hM_pos
          have hcast2 : (M : ℝ) * ((j.1 * N i / M : ℕ) : ℝ) + (((j.1 * N i) % M : ℕ) : ℝ) =
              ((j.1 * N i : ℕ) : ℝ) := by exact_mod_cast hmod
          rw [sub_le_iff_le_add, div_le_iff₀ hM_real_pos]; linarith
        have hdiff_le : (((j.1 + 1) * N i / M - j.1 * N i / M : ℕ) : ℝ) ≤ (N i : ℝ) / (M : ℝ) + 2 := by
          rw [hcast]
          have hnum : (((j.1 + 1) * N i : ℕ) : ℝ) / (M : ℝ) - ((j.1 * N i : ℕ) : ℝ) / (M : ℝ) =
              (N i : ℝ) / (M : ℝ) := by push_cast; ring
          linarith
        have hdiv := div_le_div_of_nonneg_right hdiff_le hTi.le
        calc _ ≤ ((N i : ℝ) / (M : ℝ) + 2) / critTime μ A B α k (x i) := hdiv
          _ = (N i : ℝ) / critTime μ A B α k (x i) / (M : ℝ) + 2 / critTime μ A B α k (x i) := by ring
    exact block_sum_charFun_tendsto hk hα hQ hF hlight hx hblk_lim (v j)
  -- Apply Lévy continuity theorem on EuclideanSpace ℝ (Fin M) and continuous mapping!
  have hP_lim : Tendsto P_seq atTop (𝓝 P_lim) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun hchar_lim
  have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P_seq P_lim hP_lim
    (continuous_vecPrefixMax M)
  -- Identify the pushed-forward probability measures with μ_seq and μ_lim!
  have hseq_eq : (fun i => (P_seq i).map (continuous_vecPrefixMax M).measurable.aemeasurable) =
      fun i =>
        ⟨μ.map (dyadicPrefixMax k m (N i) (x i) A B),
         Measure.isProbabilityMeasure_map
           ((continuous_vecPrefixMax M).measurable.comp (hV_seq_m i)).aemeasurable⟩ := by
    funext i
    apply Subtype.ext
    change (μ.map (V_seq i)).map (vecPrefixMax M) = μ.map (dyadicPrefixMax k m (N i) (x i) A B)
    rw [Measure.map_map (continuous_vecPrefixMax M).measurable (hV_seq_m i)]
    rfl
  have hlim_eq : P_lim.map (continuous_vecPrefixMax M).measurable.aemeasurable =
      ⟨ν.map (fun f : Path => t ^ (1 / min α 2) * dyadicMax m f),
       Measure.isProbabilityMeasure_map (measurable_const.mul (dyadicMax_measurable m)).aemeasurable⟩ := by
    apply Subtype.ext
    change (ν.map V_lim).map (vecPrefixMax M) = ν.map (fun f : Path => t ^ (1 / min α 2) * dyadicMax m f)
    rw [Measure.map_map (continuous_vecPrefixMax M).measurable hV_lim_m]
    refine Measure.map_congr ?_
    filter_upwards [hCrit.2.1] with f ⟨hf0, _⟩
    dsimp only [Function.comp_def, vecPrefixMax, V_lim, dyadicMax]
    have htel : ∀ r ≤ M,
        (∑ j : Fin M, if j.1 < r then t ^ (1 / min α 2) * (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) else 0) =
        t ^ (1 / min α 2) * f (dyadicGrid m r) := fun r hr => by
      induction r with
      | zero => simp [dyadicGrid, hf0]
      | succ s ih =>
        have hsplit : (∑ j : Fin M, if j.1 < s + 1 then t ^ (1 / min α 2) *
              (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) else 0) =
            (∑ j : Fin M, if j.1 < s then t ^ (1 / min α 2) *
              (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) else 0) +
            t ^ (1 / min α 2) * (f (dyadicGrid m (s + 1)) - f (dyadicGrid m s)) := by
          have hs_lt : s < M := by omega
          have h1 : ∀ j : Fin M,
              (if j.1 < s + 1 then t ^ (1 / min α 2) * (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) else 0) =
              (if j.1 < s then t ^ (1 / min α 2) * (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) else 0) +
              (if j = ⟨s, hs_lt⟩ then t ^ (1 / min α 2) * (f (dyadicGrid m (s + 1)) - f (dyadicGrid m s)) else 0) := by
            intro j
            by_cases hjs : j.1 < s
            · have hne : j ≠ ⟨s, hs_lt⟩ := fun h => by rw [h] at hjs; exact Nat.lt_irrefl _ hjs
              simp [hjs, Nat.lt_succ_of_lt hjs, hne]
            · by_cases heq : j.1 = s
              · have hj_eq : j = ⟨s, hs_lt⟩ := Fin.ext heq
                subst hj_eq; simp
              · have hne : j ≠ ⟨s, hs_lt⟩ := fun h => heq (congrArg Fin.val h)
                have hns : ¬ j.1 < s + 1 := by omega
                simp [hjs, hns, hne]
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨s, hs_lt⟩ : Fin M)
            (fun _ => t ^ (1 / min α 2) * (f (dyadicGrid m (s + 1)) - f (dyadicGrid m s)))]
          simp
        rw [hsplit, ih (Nat.le_of_succ_le hr)]
        ring
    have hsup_eq : Finset.sup' (Finset.range (M + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M))
        (fun r => ∑ j : Fin M, if j.1 < r then t ^ (1 / min α 2) *
          (f (dyadicGrid m (j.1 + 1)) - f (dyadicGrid m j.1)) else 0) =
        Finset.sup' (Finset.range (M + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M))
        (fun r => t ^ (1 / min α 2) * f (dyadicGrid m r)) := by
      refine Finset.sup'_congr _ rfl fun r hr => htel r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    rw [hsup_eq]
    have hmul_sup : ∀ (s : Finset ℕ) (hs : s.Nonempty) (c : ℝ) (_hc : 0 ≤ c) (g : ℕ → ℝ),
        s.sup' hs (fun r => c * g r) = c * s.sup' hs g := fun s hs c hc g => by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hs _ fun r hr => mul_le_mul_of_nonneg_left (Finset.le_sup' g hr) hc
      · rcases Finset.exists_mem_eq_sup' hs g with ⟨r₀, hr₀, hmax⟩
        rw [hmax]
        exact Finset.le_sup' (fun r => c * g r) hr₀
    exact hmul_sup _ _ (t ^ (1 / min α 2)) (Real.rpow_nonneg ht.le _) (fun r => f (dyadicGrid m r))
  simpa only [hseq_eq, hlim_eq] using hmap_lim

end DyadicMaxWeakLimit

#print axioms tendsto_pow_of_mul_sub_one
#print axioms scaled_charFun_sub_one_tendsto_gaussian
#print axioms scaled_charFun_sub_one_tendsto_stable
#print axioms block_sum_charFun_tendsto
#print axioms characteristicExponent_scale
#print axioms dyadicPrefixMax_weak_limit

end

end FossHalfLoad
