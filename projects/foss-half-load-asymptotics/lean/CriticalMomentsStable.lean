import CriticalMoments
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

section CharacteristicExponentBounds

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ (2 : ℕ) / 2 := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ (2 : ℕ) := by
    have hc := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at hc
    have hpyth := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  have h2 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (t / 2) ^ (2 : ℕ) ≤ (t / 2) ^ (2 : ℕ) := by
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
  rw [h1]
  linarith [show 2 * (t / 2) ^ (2 : ℕ) = t ^ (2 : ℕ) / 2 by ring]

private lemma one_sub_cos_le_abs (t : ℝ) : 1 - Real.cos t ≤ |t| := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ (2 : ℕ) := by
    have hc := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at hc
    have hpyth := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  have h2 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have h3 : |Real.sin (t / 2)| ≤ 1 := Real.abs_sin_le_one (t / 2)
  have h4 : Real.sin (t / 2) ^ (2 : ℕ) ≤ |t / 2| := by
    calc
      Real.sin (t / 2) ^ (2 : ℕ) = |Real.sin (t / 2)| * |Real.sin (t / 2)| := by
        rw [sq, ← abs_mul, abs_mul_self]
      _ ≤ 1 * |t / 2| := mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
      _ = |t / 2| := one_mul _
  rw [h1]
  have habs : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma abs_sin_sub_le_half_sq (t : ℝ) : |Real.sin t - t| ≤ t ^ (2 : ℕ) / 2 := by
  -- For u ≥ 0, 0 ≤ u - sin u ≤ u^2 / 2
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ (2 : ℕ) / 2 := by
    intro u hu
    constructor
    · linarith [Real.sin_le hu]
    · let g : ℝ → ℝ := fun s => s ^ (2 : ℕ) / 2 - (s - Real.sin s)
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (s - 1 + Real.cos s) s := by
        intro s
        have h1 : HasDerivAt (fun s : ℝ => s ^ (2 : ℕ) / 2) s s := by
          have h := (hasDerivAt_pow 2 s).div_const 2
          have hd : (((2 : ℕ) : ℝ) * s ^ (2 - 1)) / 2 = s := by norm_num
          rwa [hd] at h
        have h2 : HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos s) s :=
          (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
        have h := h1.sub h2
        have hd : s - (1 - Real.cos s) = s - 1 + Real.cos s := by ring
        rwa [hd] at h
      have hderiv_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - 1 + Real.cos s := by
        intro s hs
        let h : ℝ → ℝ := fun r => r - 1 + Real.cos r
        have hh_deriv : ∀ r : ℝ, HasDerivAt h (1 - Real.sin r) r := fun r => by
          have := ((hasDerivAt_id r).sub_const 1).add (Real.hasDerivAt_cos r)
          have hd : 1 + -Real.sin r = 1 - Real.sin r := by ring
          rwa [hd] at this
        have hmono : MonotoneOn h (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact fun r _ => (hh_deriv r).continuousAt.continuousWithinAt
          · exact fun r _ => (hh_deriv r).differentiableAt.differentiableWithinAt
          · intro r _; rw [(hh_deriv r).deriv]; linarith [Real.sin_le_one r]
        have hh0 : h 0 = 0 := by simp [h]
        exact hh0 ▸ hmono Set.self_mem_Ici hs hs
      have hmono_g : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun s _ => (hg_deriv s).continuousAt.continuousWithinAt
        · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hg_deriv s).deriv]
          exact hderiv_nn s (le_of_lt (by simpa [interior_Ici] using hs))
      have hg0 : g 0 = 0 := by simp [g]
      have hgu : 0 ≤ g u := hg0 ▸ hmono_g Set.self_mem_Ici hu hu
      simp only [g] at hgu
      linarith
  rcases le_total 0 t with ht | ht
  · have h := hpos t ht
    rw [abs_le]; constructor <;> linarith
  · have h := hpos (-t) (by linarith)
    rw [Real.sin_neg] at h
    rw [abs_le]; constructor <;> linarith [show (-t) ^ (2 : ℕ) = t ^ (2 : ℕ) by ring]

private lemma norm_exp_I_sub_one_sub_le_sq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ t ^ (2 : ℕ) := by
  set z : ℂ := Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I
  have hre : z.re = Real.cos t - 1 := by simp [z]
  have him : z.im = Real.sin t - t := by simp [z]
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have habs_re : |Real.cos t - 1| ≤ t ^ (2 : ℕ) / 2 := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one t])]
    linarith [one_sub_cos_le_half_sq t]
  have habs_im : |Real.sin t - t| ≤ t ^ (2 : ℕ) / 2 := abs_sin_sub_le_half_sq t
  rw [hre, him] at hnorm
  linarith

private lemma norm_exp_I_sub_one_sub_le_linear (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ 2 + |t| := by
  have h1 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤
      ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ + ‖(t : ℂ) * Complex.I‖ := norm_sub_le _ _
  have h2 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤
      ‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
  have h3 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h4 : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  have h5 : ‖(1 : ℂ)‖ = 1 := by simp
  linarith

private lemma norm_exp_I_sub_one_le_abs (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ 2 * |t| := by
  set z : ℂ := Complex.exp ((t : ℂ) * Complex.I) - 1
  have hre : z.re = Real.cos t - 1 := by simp [z]
  have him : z.im = Real.sin t := by simp [z]
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have habs_re : |Real.cos t - 1| ≤ |t| := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one t])]
    linarith [one_sub_cos_le_abs t]
  have habs_im : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  rw [hre, him] at hnorm
  linarith

private lemma one_sub_re_exp_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    0 ≤ 1 - (Complex.exp w).re ∧ 1 - (Complex.exp w).re ≤ 2 * ‖w‖ := by
  have hre_eq : (Complex.exp w).re = Real.exp w.re * Real.cos w.im := Complex.exp_re w
  have hexp_le1 : Real.exp w.re ≤ 1 := Real.exp_le_one_iff.mpr hw
  have hexp_pos : 0 < Real.exp w.re := Real.exp_pos w.re
  constructor
  · rw [hre_eq]
    have : Real.exp w.re * Real.cos w.im ≤ 1 * 1 := by
      have hc : Real.cos w.im ≤ 1 := Real.cos_le_one w.im
      nlinarith
    linarith
  · rw [hre_eq]
    have hsplit : 1 - Real.exp w.re * Real.cos w.im =
        (1 - Real.exp w.re) + Real.exp w.re * (1 - Real.cos w.im) := by ring
    have h1 : 1 - Real.exp w.re ≤ -w.re := by linarith [Real.add_one_le_exp w.re]
    have h1' : -w.re ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w
      rw [abs_of_nonpos hw] at this
      exact this
    have h2 : Real.exp w.re * (1 - Real.cos w.im) ≤ 1 * |w.im| :=
      mul_le_mul hexp_le1 (one_sub_cos_le_abs w.im) (by linarith [Real.cos_le_one w.im]) zero_le_one
    have h2' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    linarith

private lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ := by
  set z : ℂ := Complex.exp w - 1
  have hre : z.re = (Complex.exp w).re - 1 := by simp [z]
  have him : z.im = Real.exp w.re * Real.sin w.im := by simp [z, Complex.exp_im]
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h1 := one_sub_re_exp_le_of_re_nonpos hw
  have habs_re : |z.re| ≤ 2 * ‖w‖ := by
    rw [hre, abs_of_nonpos (by linarith [h1.1])]
    linarith [h1.2]
  have habs_im : |z.im| ≤ ‖w‖ := by
    rw [him, abs_mul, abs_of_pos (Real.exp_pos w.re)]
    have h_e : Real.exp w.re ≤ 1 := Real.exp_le_one_iff.mpr hw
    have h_s : |Real.sin w.im| ≤ |w.im| := Real.abs_sin_le_abs
    have h_im : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    calc
      Real.exp w.re * |Real.sin w.im| ≤ 1 * |w.im| := mul_le_mul h_e h_s (abs_nonneg _) zero_le_one
      _ = |w.im| := one_mul _
      _ ≤ ‖w‖ := h_im
  linarith

/-- For `1 < α < 2`, the Lévy integrand in `characteristicExponent α u` is integrable on `(0, ∞)`,
    its real part is nonpositive (strictly negative at `u = 1`), and
    `‖characteristicExponent α u‖ ≤ (α / (2 - α) + 2 + α / (α - 1)) * |u| ^ α`. -/
theorem characteristicExponent_stable_bounds {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (u : ℝ) :
    let C := α / (2 - α) + 2 + α / (α - 1)
    IntegrableOn (fun z : ℝ =>
        ((α * z ^ (-α - 1) : ℝ) : ℂ) *
          (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I))
      (Set.Ioi (0 : ℝ)) volume ∧
    (characteristicExponent α u).re ≤ 0 ∧
    ‖characteristicExponent α u‖ ≤ C * |u| ^ α := by
  intro C
  set g : ℝ → ℂ := fun z =>
    ((α * z ^ (-α - 1) : ℝ) : ℂ) *
      (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I)
  have hα0 : 0 < α := by linarith
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Measurable (fun z : ℝ => ((α * z ^ (-α - 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_id.pow_const _))
    have h2 : Measurable (fun z : ℝ =>
        Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I) := by
      have hlin : Measurable (fun z : ℝ => ((u * z : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul measurable_const
      exact ((Complex.continuous_exp.measurable.comp hlin).sub measurable_const).sub hlin
    exact (h1.mul h2).aestronglyMeasurable
  by_cases hu : u = 0
  · subst hu
    have hg0 : g = 0 := by ext z; simp [g]
    have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by rw [hg0]; exact integrableOn_zero
    have hce0 : characteristicExponent α 0 = 0 := by
      unfold characteristicExponent
      rw [if_pos hα2]
      change ∫ z in Set.Ioi (0 : ℝ), g z = 0
      rw [hg0]; simp
    refine ⟨hint, by simp [hce0], ?_⟩
    rw [hce0, norm_zero, abs_zero, Real.zero_rpow hα0.ne', mul_zero]
  · set r : ℝ := |u|⁻¹
    have habs_u : 0 < |u| := abs_pos.mpr hu
    have hr_pos : 0 < r := inv_pos.mpr habs_u
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) r ∪ Set.Ioi r := by
      ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hz; by_cases h : z ≤ r; exact Or.inl ⟨hz, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hz, _⟩ | hz); exact hz; exact lt_trans hr_pos hz
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) := by
      rw [Set.disjoint_left]; intro z h1 h2; exact not_le_of_gt h2 h1.2
    -- Integrability and norm bound on (0, r]
    have hint_low_dom : IntegrableOn (fun z : ℝ => α * u ^ (2 : ℕ) * z ^ (1 - α)) (Set.Ioc (0 : ℝ) r) volume := by
      have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := r) (r := 1 - α) (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le] at h1
      exact h1.const_mul (α * u ^ (2 : ℕ))
    have hint_low : IntegrableOn g (Set.Ioc (0 : ℝ) r) volume := by
      refine hint_low_dom.mono' (hg_meas.mono_set (by rw [hsplit]; exact Set.subset_union_left)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hz0 : 0 < z := hz.1
      have hnorm_fac : ‖((α * z ^ (-α - 1) : ℝ) : ℂ)‖ = α * z ^ (-α - 1) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))]
      have hstep1 : ‖g z‖ ≤ α * z ^ (-α - 1) * (u * z) ^ (2 : ℕ) := by
        simp only [g, norm_mul, hnorm_fac]
        exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_le_sq (u * z))
          (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))
      have hpow : z ^ (-α - 1) * z ^ (2 : ℕ) = z ^ (1 - α) := by
        rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz0]; congr 1; ring
      have hrearr : α * z ^ (-α - 1) * (u * z) ^ (2 : ℕ) = α * u ^ (2 : ℕ) * z ^ (1 - α) := by
        calc
          α * z ^ (-α - 1) * (u * z) ^ (2 : ℕ)
              = α * u ^ (2 : ℕ) * (z ^ (-α - 1) * z ^ (2 : ℕ)) := by ring
          _ = α * u ^ (2 : ℕ) * z ^ (1 - α) := by rw [hpow]
      linarith
    -- Integrability and norm bound on (r, ∞)
    have hint_hi_dom1 : IntegrableOn (fun z : ℝ => 2 * α * z ^ (-α - 1)) (Set.Ioi r) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hr_pos).const_mul (2 * α)
    have hint_hi_dom2 : IntegrableOn (fun z : ℝ => α * |u| * z ^ (-α)) (Set.Ioi r) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hr_pos).const_mul (α * |u|)
    have hint_hi_dom : IntegrableOn (fun z : ℝ => 2 * α * z ^ (-α - 1) + α * |u| * z ^ (-α)) (Set.Ioi r) volume :=
      hint_hi_dom1.add hint_hi_dom2
    have hint_hi : IntegrableOn g (Set.Ioi r) volume := by
      refine hint_hi_dom.mono' (hg_meas.mono_set (by rw [hsplit]; exact Set.subset_union_right)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := lt_trans hr_pos hz
      have hnorm_fac : ‖((α * z ^ (-α - 1) : ℝ) : ℂ)‖ = α * z ^ (-α - 1) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))]
      have hstep1 : ‖g z‖ ≤ α * z ^ (-α - 1) * (2 + |u * z|) := by
        simp only [g, norm_mul, hnorm_fac]
        exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_le_linear (u * z))
          (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))
      have hpow : z ^ (-α - 1) * z = z ^ (-α) := by
        have h1 : z ^ (-α - 1 + 1) = z ^ (-α - 1) * z := by rw [Real.rpow_add hz0, Real.rpow_one]
        rw [← h1]; congr 1; ring
      have hrearr : α * z ^ (-α - 1) * (2 + |u * z|) = 2 * α * z ^ (-α - 1) + α * |u| * z ^ (-α) := by
        rw [abs_mul, abs_of_pos hz0]
        calc
          α * z ^ (-α - 1) * (2 + |u| * z)
              = 2 * α * z ^ (-α - 1) + α * |u| * (z ^ (-α - 1) * z) := by ring
          _ = 2 * α * z ^ (-α - 1) + α * |u| * z ^ (-α) := by rw [hpow]
      linarith
    have hint_all : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
      rw [hsplit]; exact hint_low.union hint_hi
    -- Real part ≤ 0
    have hre_nonpos : (characteristicExponent α u).re ≤ 0 := by
      unfold characteristicExponent
      rw [if_pos hα2]
      change (∫ z in Set.Ioi (0 : ℝ), g z).re ≤ 0
      have hre_comm : (∫ z in Set.Ioi (0 : ℝ), g z).re = ∫ z in Set.Ioi (0 : ℝ), (g z).re :=
        (Complex.reCLM.integral_comp_comm hint_all).symm
      rw [hre_comm]
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := hz
      have hre_z : (g z).re = α * z ^ (-α - 1) * (Real.cos (u * z) - 1) := by
        simp [g, Complex.exp_re]
      rw [hre_z]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))
        (by linarith [Real.cos_le_one (u * z)])
    -- Norm bound by splitting the integral
    have hnorm_bound : ‖characteristicExponent α u‖ ≤ C * |u| ^ α := by
      unfold characteristicExponent
      rw [if_pos hα2]
      change ‖∫ z in Set.Ioi (0 : ℝ), g z‖ ≤ C * |u| ^ α
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_low hint_hi]
      have htri : ‖(∫ z in Set.Ioc (0 : ℝ) r, g z) + ∫ z in Set.Ioi r, g z‖ ≤
          ‖∫ z in Set.Ioc (0 : ℝ) r, g z‖ + ‖∫ z in Set.Ioi r, g z‖ := norm_add_le _ _
      -- Bound low part
      have hlow_eval : ∫ z in Set.Ioc (0 : ℝ) r, α * u ^ (2 : ℕ) * z ^ (1 - α) =
          (α / (2 - α)) * |u| ^ α := by
        rw [← intervalIntegral.integral_of_le hr_pos.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < 1 - α))]
        have hexp : (1 - α) + 1 = 2 - α := by ring
        rw [hexp, Real.zero_rpow (by linarith), sub_zero]
        have hrpow : r ^ (2 - α) = |u| ^ (α - 2) := by
          dsimp only [r]
          rw [Real.inv_rpow habs_u.le, ← Real.rpow_neg habs_u.le]
          congr 1; ring
        have hu_sq : u ^ (2 : ℕ) = |u| ^ (2 : ℝ) := by
          rw [← sq_abs u, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hcomb : |u| ^ (2 : ℝ) * |u| ^ (α - 2) = |u| ^ α := by
          rw [← Real.rpow_add habs_u]; congr 1; ring
        rw [hrpow, hu_sq]
        calc
          α * |u| ^ (2 : ℝ) * (|u| ^ (α - 2) / (2 - α))
              = (α / (2 - α)) * (|u| ^ (2 : ℝ) * |u| ^ (α - 2)) := by ring
          _ = (α / (2 - α)) * |u| ^ α := by rw [hcomb]
      have hlow_le : ‖∫ z in Set.Ioc (0 : ℝ) r, g z‖ ≤ (α / (2 - α)) * |u| ^ α := by
        rw [← hlow_eval]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_low.norm hint_low_dom ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        have hz0 : 0 < z := hz.1
        have hnorm_fac : ‖((α * z ^ (-α - 1) : ℝ) : ℂ)‖ = α * z ^ (-α - 1) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))]
        have hpow : z ^ (-α - 1) * z ^ (2 : ℕ) = z ^ (1 - α) := by
          rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz0]; congr 1; ring
        calc
          ‖g z‖ ≤ α * z ^ (-α - 1) * (u * z) ^ (2 : ℕ) := by
            simp only [g, norm_mul, hnorm_fac]
            exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_le_sq (u * z))
              (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))
          _ = α * u ^ (2 : ℕ) * (z ^ (-α - 1) * z ^ (2 : ℕ)) := by ring
          _ = α * u ^ (2 : ℕ) * z ^ (1 - α) := by rw [hpow]
      -- Bound high part
      have hhi_eval : ∫ z in Set.Ioi r, (2 * α * z ^ (-α - 1) + α * |u| * z ^ (-α)) =
          (2 + α / (α - 1)) * |u| ^ α := by
        rw [integral_add hint_hi_dom1 hint_hi_dom2, integral_const_mul, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith) hr_pos, integral_Ioi_rpow_of_lt (by linarith) hr_pos]
        have h1 : (-α - 1) + 1 = -α := by ring
        have h2 : -α + 1 = -(α - 1) := by ring
        rw [h1, h2]
        have hr1 : r ^ (-α) = |u| ^ α := by
          dsimp only [r]; rw [Real.inv_rpow habs_u.le, Real.rpow_neg habs_u.le, inv_inv]
        have hr2 : r ^ (-(α - 1)) = |u| ^ (α - 1) := by
          dsimp only [r]; rw [Real.inv_rpow habs_u.le, Real.rpow_neg habs_u.le, inv_inv]
        have hcomb : |u| * |u| ^ (α - 1) = |u| ^ α := by
          have h := Real.rpow_add habs_u 1 (α - 1)
          rw [Real.rpow_one, show (1 : ℝ) + (α - 1) = α by ring] at h
          exact h.symm
        rw [hr1, hr2]
        have hα_ne : α ≠ 0 := hα0.ne'
        have hα1_ne : α - 1 ≠ 0 := by linarith
        calc
          2 * α * (-(|u| ^ α) / -α) + α * |u| * (-(|u| ^ (α - 1)) / -(α - 1))
              = 2 * |u| ^ α + (α / (α - 1)) * (|u| * |u| ^ (α - 1)) := by
                field_simp [hα_ne, hα1_ne]
          _ = (2 + α / (α - 1)) * |u| ^ α := by rw [hcomb]; ring
      have hhi_le : ‖∫ z in Set.Ioi r, g z‖ ≤ (2 + α / (α - 1)) * |u| ^ α := by
        rw [← hhi_eval]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_hi.norm hint_hi_dom ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz0 : 0 < z := lt_trans hr_pos hz
        have hnorm_fac : ‖((α * z ^ (-α - 1) : ℝ) : ℂ)‖ = α * z ^ (-α - 1) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))]
        have hpow : z ^ (-α - 1) * z = z ^ (-α) := by
          have h1 : z ^ (-α - 1 + 1) = z ^ (-α - 1) * z := by rw [Real.rpow_add hz0, Real.rpow_one]
          rw [← h1]; congr 1; ring
        calc
          ‖g z‖ ≤ α * z ^ (-α - 1) * (2 + |u * z|) := by
            simp only [g, norm_mul, hnorm_fac]
            exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_le_linear (u * z))
              (mul_nonneg hα0.le (Real.rpow_nonneg hz0.le _))
          _ = 2 * α * z ^ (-α - 1) + α * |u| * (z ^ (-α - 1) * z) := by
            rw [abs_mul, abs_of_pos hz0]; ring
          _ = 2 * α * z ^ (-α - 1) + α * |u| * z ^ (-α) := by rw [hpow]
      have hC_split : (α / (2 - α)) * |u| ^ α + (2 + α / (α - 1)) * |u| ^ α = C * |u| ^ α := by
        dsimp only [C]; ring
      linarith
    exact ⟨hint_all, hre_nonpos, hnorm_bound⟩

/-- For `1 < α < 2`, `Re(characteristicExponent α 1) < 0`. -/
theorem characteristicExponent_re_one_neg {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (characteristicExponent α 1).re < 0 := by
  have hα0 : 0 < α := by linarith
  have hb := characteristicExponent_stable_bounds hα1 hα2 1
  unfold characteristicExponent
  rw [if_pos hα2]
  have hre_comm : (∫ z in Set.Ioi (0 : ℝ),
      ((α * z ^ (-α - 1) : ℝ) : ℂ) *
        (Complex.exp (((1 * z : ℝ) : ℂ) * Complex.I) - 1 - ((1 * z : ℝ) : ℂ) * Complex.I)).re =
      ∫ z in Set.Ioi (0 : ℝ), α * z ^ (-α - 1) * (Real.cos z - 1) := by
    refine (Complex.reCLM.integral_comp_comm hb.1).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    simp [Complex.exp_re]
  rw [hre_comm]
  have hint_re : IntegrableOn (fun z : ℝ => α * z ^ (-α - 1) * (Real.cos z - 1)) (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun z : ℝ => Complex.reCLM (((α * z ^ (-α - 1) : ℝ) : ℂ) *
        (Complex.exp (((1 * z : ℝ) : ℂ) * Complex.I) - 1 - ((1 * z : ℝ) : ℂ) * Complex.I)))
        (Set.Ioi (0 : ℝ)) volume := Complex.reCLM.integrable_comp hb.1
    refine h1.congr (ae_of_all _ fun z => ?_)
    simp [Complex.exp_re]
  -- Compare with integral over [π / 4, π / 2] where cos z ≤ cos(π / 4) < 1
  set a₀ : ℝ := Real.pi / 4
  set b₀ : ℝ := Real.pi / 2
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith [Real.pi_pos]
  have hsub : Set.Icc a₀ b₀ ⊆ Set.Ioi (0 : ℝ) := fun z hz => lt_of_lt_of_le ha₀_pos hz.1
  have hnonpos : ∀ z ∈ Set.Ioi (0 : ℝ), α * z ^ (-α - 1) * (Real.cos z - 1) ≤ 0 := fun z hz =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα0.le (Real.rpow_nonneg (le_of_lt hz) _))
      (by linarith [Real.cos_le_one z])
  have hle_icc : ∫ z in Set.Ioi (0 : ℝ), α * z ^ (-α - 1) * (Real.cos z - 1) ≤
      ∫ z in Set.Icc a₀ b₀, α * z ^ (-α - 1) * (Real.cos z - 1) := by
    have hneg_int := setIntegral_mono_set (s := Set.Icc a₀ b₀) (t := Set.Ioi (0 : ℝ))
      (f := fun z => -(α * z ^ (-α - 1) * (Real.cos z - 1))) hint_re.neg
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => by
        show 0 ≤ -(α * z ^ (-α - 1) * (Real.cos z - 1)); linarith [hnonpos z hz])
      (Eventually.of_forall hsub)
    rw [integral_neg, integral_neg] at hneg_int
    linarith
  have hcos_lt : Real.cos a₀ < 1 := by
    have ha_le_pi : a₀ ≤ Real.pi := by dsimp [a₀]; linarith [Real.pi_pos]
    have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨ha₀_pos.le, ha_le_pi⟩) ha₀_pos
    simpa [Real.cos_zero] using this
  have hcos_on : ∀ z ∈ Set.Icc a₀ b₀, Real.cos z ≤ Real.cos a₀ := fun z hz =>
    Real.strictAntiOn_cos.antitoneOn
      (Set.mem_Icc.mpr ⟨ha₀_pos.le, by dsimp [a₀]; linarith [Real.pi_pos]⟩)
      (Set.mem_Icc.mpr ⟨le_trans ha₀_pos.le hz.1, le_trans hz.2 (by dsimp [b₀]; linarith [Real.pi_pos])⟩) hz.1
  have hconst_le : ∫ z in Set.Icc a₀ b₀, α * z ^ (-α - 1) * (Real.cos z - 1) ≤
      ∫ _ in Set.Icc a₀ b₀, α * b₀ ^ (-α - 1) * (Real.cos a₀ - 1) := by
    refine setIntegral_mono_on (hint_re.mono_set hsub)
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Icc fun z hz => ?_
    have hz_pos : 0 < z := lt_of_lt_of_le ha₀_pos hz.1
    have hpow_ge : b₀ ^ (-α - 1) ≤ z ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hz_pos hz.2 (by linarith)
    have hc_le : Real.cos z - 1 ≤ Real.cos a₀ - 1 := by linarith [hcos_on z hz]
    have hc1_neg : Real.cos a₀ - 1 < 0 := by linarith
    calc
      α * z ^ (-α - 1) * (Real.cos z - 1)
          ≤ α * z ^ (-α - 1) * (Real.cos a₀ - 1) :=
            mul_le_mul_of_nonneg_left hc_le (mul_nonneg hα0.le (Real.rpow_nonneg hz_pos.le _))
      _ ≤ α * b₀ ^ (-α - 1) * (Real.cos a₀ - 1) := by
            nlinarith [mul_le_mul_of_nonneg_left hpow_ge hα0.le]
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab₀.le)] at hconst_le
  have hneg_rhs : (b₀ - a₀) • (α * b₀ ^ (-α - 1) * (Real.cos a₀ - 1)) < 0 := by
    rw [smul_eq_mul]
    have hpow_pos : 0 < b₀ ^ (-α - 1) := Real.rpow_pos_of_pos (lt_trans ha₀_pos hab₀) _
    have h1 : 0 < α * b₀ ^ (-α - 1) := mul_pos hα0 hpow_pos
    have h2 : Real.cos a₀ - 1 < 0 := by linarith
    have h3 : 0 < b₀ - a₀ := sub_pos.mpr hab₀
    exact mul_neg_of_pos_of_neg h3 (mul_neg_of_pos_of_neg h1 h2)
  linarith

end CharacteristicExponentBounds

section TruncationAndStableTails

/-- Standard truncation inequality: for any measurable real `Y` on a probability space `P` and `x > 0`,
    `(P {ω | x ≤ |Y ω|}).toReal ≤ x * ∫ u in Ioc 0 (2 / x), (1 - (∫ ω, exp((u * Y ω) * I) ∂P).re)`. -/
theorem tail_le_charFun_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {x : ℝ} (hx : 0 < x) :
    (P {ω | x ≤ |Y ω|}).toReal ≤
      x * ∫ u in Set.Ioc (0 : ℝ) (2 / x),
        (1 - (∫ ω, Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) ∂P).re) := by
  set a : ℝ := 2 / x
  have ha : 0 < a := by positivity
  -- Inner integral: for every y, ∫ u in Ioc 0 a, (1 - cos(u * y)) ≥ (if x ≤ |y| then 1 / x else 0)
  have hinner : ∀ y : ℝ,
      Set.indicator {y : ℝ | x ≤ |y|} (fun _ => 1 / x) y ≤
        ∫ u in Set.Ioc (0 : ℝ) a, (1 - Real.cos (u * y)) := by
    intro y
    rw [← intervalIntegral.integral_of_le ha.le]
    by_cases hy : x ≤ |y|
    · have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
      rw [Set.indicator_of_mem (show y ∈ {y : ℝ | x ≤ |y|} from hy)]
      have hprim : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u - Real.sin (u * y) / y) (1 - Real.cos (u * y)) u := by
        intro u
        have h1 : HasDerivAt (fun u : ℝ => u * y) y u := by simpa using (hasDerivAt_id u).mul_const y
        have h2 : HasDerivAt (fun u : ℝ => Real.sin (u * y)) (Real.cos (u * y) * y) u :=
          h1.sin
        have h3 := (hasDerivAt_id u).sub (h2.div_const y)
        have hd : 1 - Real.cos (u * y) * y / y = 1 - Real.cos (u * y) := by field_simp [hy_ne]
        rwa [hd] at h3
      have hint_u : IntervalIntegrable (fun u : ℝ => 1 - Real.cos (u * y)) volume 0 a :=
        (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hprim u) hint_u]
      simp only [zero_mul, Real.sin_zero, zero_div, sub_zero]
      have hsin_le : Real.sin (a * y) / y ≤ 1 / x := by
        have habs : |Real.sin (a * y) / y| ≤ 1 / x := by
          rw [abs_div]
          calc
            |Real.sin (a * y)| / |y| ≤ 1 / |y| := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg y)
            _ ≤ 1 / x := one_div_le_one_div_of_le hx hy
        exact (abs_le.mp habs).2
      dsimp only [a]
      linarith [show 2 / x - 1 / x = 1 / x by ring]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | x ≤ |y|} from hy)]
      exact intervalIntegral.integral_nonneg ha.le fun u _ => by linarith [Real.cos_le_one (u * y)]
  -- Integrate hinner over Ω with respect to P and swap integrals via Fubini
  have hmeas_set : MeasurableSet {ω | x ≤ |Y ω|} := measurableSet_le measurable_const hY.abs
  have hlhs_eq : (1 / x) * (P {ω | x ≤ |Y ω|}).toReal =
      ∫ ω, Set.indicator {ω | x ≤ |Y ω|} (fun _ => 1 / x) ω ∂P := by
    rw [integral_indicator_const _ hmeas_set, smul_eq_mul, mul_comm, Measure.real]
  have hprod_int : Integrable (Function.uncurry fun (ω : Ω) (u : ℝ) => 1 - Real.cos (u * Y ω))
      (P.prod (volume.restrict (Set.Ioc (0 : ℝ) a))) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) a)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound ?_ 2 (ae_of_all _ fun p => ?_)
    · exact (measurable_const.sub
        (Real.continuous_cos.measurable.comp (measurable_snd.mul (hY.comp measurable_fst)))).aestronglyMeasurable
    · rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one (p.2 * Y p.1)])]
      linarith [Real.neg_one_le_cos (p.2 * Y p.1)]
  have hstep1 : ∫ ω, Set.indicator {ω | x ≤ |Y ω|} (fun _ => 1 / x) ω ∂P ≤
      ∫ ω, (∫ u in Set.Ioc (0 : ℝ) a, (1 - Real.cos (u * Y ω))) ∂P := by
    refine integral_mono ((integrable_const (1 / x)).indicator hmeas_set)
      (hprod_int.integral_prod_left) fun ω => ?_
    have hcomp : Set.indicator {ω | x ≤ |Y ω|} (fun _ => 1 / x) ω =
        Set.indicator {y : ℝ | x ≤ |y|} (fun _ => 1 / x) (Y ω) := by
      simp only [Set.indicator, Set.mem_setOf_eq]
    rw [hcomp]
    exact hinner (Y ω)
  have hswap := integral_integral_swap hprod_int
  have hinner_re : ∀ u : ℝ,
      (∫ ω, (1 - Real.cos (u * Y ω)) ∂P) =
        1 - (∫ ω, Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) ∂P).re := by
    intro u
    have hint_exp : Integrable (fun ω => Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I)) P := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hY)).mul measurable_const)).aestronglyMeasurable
    have hre_comm : (∫ ω, Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) ∂P).re =
        ∫ ω, Real.cos (u * Y ω) ∂P := by
      refine (Complex.reCLM.integral_comp_comm hint_exp).symm.trans ?_
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [Complex.exp_re]
    have hint_cos : Integrable (fun ω => Real.cos (u * Y ω)) P := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      exact (Real.continuous_cos.measurable.comp (measurable_const.mul hY)).aestronglyMeasurable
    rw [hre_comm, integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, probReal_univ, one_smul]
  have hineq : (1 / x) * (P {ω | x ≤ |Y ω|}).toReal ≤
      ∫ u in Set.Ioc (0 : ℝ) a,
        (1 - (∫ ω, Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) ∂P).re) := by
    rw [hlhs_eq]
    refine hstep1.trans_eq ?_
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => hinner_re u
  have hx_mul := mul_le_mul_of_nonneg_left hineq hx.le
  rwa [← mul_assoc, mul_one_div_cancel hx.ne', one_mul] at hx_mul

/-- Uniform `α`-stable increment tail bound for any `CriticalLaw α ν` with `1 < α < 2`:
    for all `0 ≤ a ≤ b` (`a b : ℚ`) and all `x > 0`,
    `ν {f | x ≤ |f b - f a|} ≤ ENNReal.ofReal (C_α * (b - a) * x ^ (-α))`. -/
theorem criticalLaw_stable_increment_tail {α : ℝ} {ν : Measure Path}
    (hα1 : 1 < α) (hα2 : α < 2) (hC : CriticalLaw α ν) :
    ∃ C > 0, ∀ {a b : ℚ}, 0 ≤ a → a ≤ b → ∀ {x : ℝ}, 0 < x →
      ν {f | x ≤ |f b - f a|} ≤ ENNReal.ofReal (C * ((b - a : ℚ) : ℝ) * x ^ (-α)) := by
  haveI : IsProbabilityMeasure ν := hC.1
  set C₀ : ℝ := α / (2 - α) + 2 + α / (α - 1)
  have hC₀ : 0 < C₀ := by
    have h1 : 0 < α / (2 - α) := div_pos (by linarith) (by linarith)
    have h2 : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
    dsimp only [C₀]; linarith
  set C : ℝ := 2 * C₀ * (2 : ℝ) ^ (α + 1) / (α + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {a b} ha hab {x} hx => ?_⟩
  have hba_nn : 0 ≤ ((b - a : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hab
  have htrunc := tail_le_charFun_integral (P := ν) ((measurable_pi_apply b).sub (measurable_pi_apply a)) hx
  have hbound_int :
      ∫ u in Set.Ioc (0 : ℝ) (2 / x),
        (1 - (∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂ν).re) ≤
      ∫ u in Set.Ioc (0 : ℝ) (2 / x), (2 * ((b - a : ℚ) : ℝ) * C₀ * u ^ α) := by
    have hint_rhs : IntegrableOn (fun u : ℝ => 2 * ((b - a : ℚ) : ℝ) * C₀ * u ^ α)
        (Set.Ioc (0 : ℝ) (2 / x)) volume := by
      have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 / x) (r := α) (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at h1
      exact h1.const_mul _
    have hint_lhs : IntegrableOn (fun u : ℝ =>
        1 - (∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂ν).re)
        (Set.Ioc (0 : ℝ) (2 / x)) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 / x))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine hint_rhs.mono' ?_ ?_
      · -- Measurable via continuity of u ↦ exp((b - a) * characteristicExponent α u)?
        -- Better: rewrite the integrand using hC.2.2.1!
        -- Wait: we only know it's continuous via Fubini or dominated convergence; let's prove AEStronglyMeasurable from hC.2.2.1 directly?
        -- Actually Fubini ALREADY gave us IntegrableOn for u ↦ ∫ f, (1 - cos(u * (f b - f a))) ∂ν!
        have hprod : Integrable (Function.uncurry fun (f : Path) (u : ℝ) => 1 - Real.cos (u * (f b - f a)))
            (ν.prod (volume.restrict (Set.Ioc (0 : ℝ) (2 / x)))) := by
          refine Integrable.of_bound ?_ 2 (ae_of_all _ fun p => ?_)
          · exact (measurable_const.sub (Real.continuous_cos.measurable.comp
              (measurable_snd.mul (((measurable_pi_apply b).comp measurable_fst).sub
                ((measurable_pi_apply a).comp measurable_fst))))).aestronglyMeasurable
          · rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [Real.cos_le_one (p.2 * (p.1 b - p.1 a))])]
            linarith [Real.neg_one_le_cos (p.2 * (p.1 b - p.1 a))]
        have hint_fub := hprod.integral_prod_right
        refine hint_fub.aestronglyMeasurable.congr (ae_of_all _ fun u => ?_)
        dsimp only [Function.uncurry_apply_pair]
        have hint_exp : Integrable (fun f : Path => Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I)) ν :=
          Integrable.of_bound
            (Complex.continuous_exp.measurable.comp
              ((Complex.continuous_ofReal.measurable.comp
                (measurable_const.mul ((measurable_pi_apply b).sub (measurable_pi_apply a)))).mul measurable_const)).aestronglyMeasurable
            1 (ae_of_all _ fun f => by rw [Complex.norm_exp_ofReal_mul_I])
        have hre_comm : (∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂ν).re =
            ∫ f : Path, Real.cos (u * (f b - f a)) ∂ν := by
          refine (Complex.reCLM.integral_comp_comm hint_exp).symm.trans ?_
          exact integral_congr_ae (ae_of_all _ fun f => by simp [Complex.exp_re])
        have hint_cos : Integrable (fun f : Path => Real.cos (u * (f b - f a))) ν :=
          Integrable.of_bound
            (Real.continuous_cos.measurable.comp
              (measurable_const.mul ((measurable_pi_apply b).sub (measurable_pi_apply a)))).aestronglyMeasurable
            1 (ae_of_all _ fun f => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        rw [hre_comm, integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, probReal_univ, one_smul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [hC.2.2.1 a b ha hab u]
        have hce := characteristicExponent_stable_bounds hα1 hα2 u
        set w : ℂ := (((b - a : ℚ) : ℝ) : ℂ) * characteristicExponent α u
        have hw_re : w.re ≤ 0 := by
          simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos hba_nn hce.2.1
        have h1 := one_sub_re_exp_le_of_re_nonpos hw_re
        have hw_norm : ‖w‖ ≤ ((b - a : ℚ) : ℝ) * (C₀ * u ^ α) := by
          simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hba_nn]
          have hce2 := hce.2.2
          rw [abs_of_pos hu.1] at hce2
          exact mul_le_mul_of_nonneg_left hce2 hba_nn
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        linarith
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [hC.2.2.1 a b ha hab u]
    have hce := characteristicExponent_stable_bounds hα1 hα2 u
    set w : ℂ := (((b - a : ℚ) : ℝ) : ℂ) * characteristicExponent α u
    have hw_re : w.re ≤ 0 := by
      simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hba_nn hce.2.1
    have h1 := one_sub_re_exp_le_of_re_nonpos hw_re
    have hw_norm : ‖w‖ ≤ ((b - a : ℚ) : ℝ) * (C₀ * u ^ α) := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hba_nn]
      have hce2 := hce.2.2
      rw [abs_of_pos hu.1] at hce2
      exact mul_le_mul_of_nonneg_left hce2 hba_nn
    linarith
  have heval_rhs :
      x * ∫ u in Set.Ioc (0 : ℝ) (2 / x), (2 * ((b - a : ℚ) : ℝ) * C₀ * u ^ α) =
        C * ((b - a : ℚ) : ℝ) * x ^ (-α) := by
    rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < α)), Real.zero_rpow (by linarith), sub_zero]
    rw [Real.div_rpow (by norm_num) hx.le]
    have hx_pow : x * ((2 : ℝ) ^ (α + 1) / x ^ (α + 1)) = (2 : ℝ) ^ (α + 1) * x ^ (-α) := by
      have h1 : x ^ (α + 1) = x ^ α * x := by rw [Real.rpow_add hx, Real.rpow_one]
      rw [h1, Real.rpow_neg hx.le]
      have hxα : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
      field_simp [hx.ne', hxα]
    calc
      x * (2 * ((b - a : ℚ) : ℝ) * C₀ * ((2 : ℝ) ^ (α + 1) / x ^ (α + 1) / (α + 1)))
          = (2 * C₀ / (α + 1)) * ((b - a : ℚ) : ℝ) * (x * ((2 : ℝ) ^ (α + 1) / x ^ (α + 1))) := by ring
      _ = (2 * C₀ / (α + 1)) * ((b - a : ℚ) : ℝ) * ((2 : ℝ) ^ (α + 1) * x ^ (-α)) := by rw [hx_pow]
      _ = C * ((b - a : ℚ) : ℝ) * x ^ (-α) := by dsimp only [C]; ring
  have hreal_le : (ν {f | x ≤ |f b - f a|}).toReal ≤ C * ((b - a : ℚ) : ℝ) * x ^ (-α) := by
    have hmul := mul_le_mul_of_nonneg_left hbound_int hx.le
    dsimp only [Pi.sub_apply] at htrunc
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- For `1 < α < 2`, `supOnUnit f = ⨆ n, dyadicMax n f` almost surely under any `CriticalLaw α ν`. -/
theorem supOnUnit_eq_iSup_dyadic_ae_stable {α : ℝ} {ν : Measure Path}
    (hα1 : 1 < α) (hα2 : α < 2) (hC : CriticalLaw α ν) :
    ∀ᵐ f ∂ν, supOnUnit f = ⨆ n : ℕ, dyadicMax n f := by
  haveI : IsProbabilityMeasure ν := hC.1
  obtain ⟨C, hC_pos, htail⟩ := criticalLaw_stable_increment_tail hα1 hα2 hC
  have hper_q : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ᵐ f ∂ν, f q ≤ ⨆ n : ℕ, dyadicMax n f := by
    intro q hq0 hq1
    let jn : ℕ → ℕ := fun n => Nat.floor ((q : ℝ) * ((2 ^ n : ℕ) : ℝ))
    let dn : ℕ → ℚ := fun n => dyadicGrid n (jn n)
    have hjn_le : ∀ n, jn n ≤ 2 ^ n := fun n => by
      dsimp only [jn]
      have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
      exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ n)])
    have hdn_le_q : ∀ n, dn n ≤ q := fun n => by
      have h2 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      have hfl : ((jn n : ℕ) : ℝ) ≤ (q : ℝ) * ((2 ^ n : ℕ) : ℝ) :=
        Nat.floor_le (mul_nonneg (by exact_mod_cast hq0) h2.le)
      have hdiv : ((jn n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (q : ℝ) := (div_le_iff₀ h2).mpr hfl
      have hdiv' : ((dn n : ℚ) : ℝ) ≤ (q : ℝ) := by
        dsimp only [dn, dyadicGrid]; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]; exact hdiv
      exact Rat.cast_le.mp hdiv'
    have hdn_nn : ∀ n, 0 ≤ dn n := fun n => (dyadicGrid_mem_Icc (hjn_le n)).1
    have hq_sub_dn : ∀ n, ((q - dn n : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) := fun n => by
      have h2 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      have hlt : (q : ℝ) * ((2 ^ n : ℕ) : ℝ) < ((jn n : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdn_cast : (dn n : ℝ) = ((jn n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
        dsimp only [dn, dyadicGrid]; push_cast; rfl
      rw [Rat.cast_sub, hdn_cast, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
      have hmul : ((q : ℝ) - ((jn n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) < 1 := by
        field_simp [h2.ne']; linarith
      have hpow : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [← hpow]
      exact (le_div_iff₀ h2).mpr hmul.le
    -- Pick threshold ε n = 2 ^ (-n / (2 * α)) so ε n ^ (-α) = 2 ^ (n / 2)
    let ε : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(n : ℝ) / (2 * α))
    have hε_pos : ∀ n, 0 < ε n := fun n => Real.rpow_pos_of_pos (by norm_num) _
    have hε_tend0 : Tendsto ε atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ => (n : ℝ) / (2 * α)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by linarith)
      have hbase : Tendsto (fun t : ℝ => ((2 : ℝ) ^ (-t))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => Real.exp (-(Real.log 2 * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) tendsto_id))
        refine h1.congr fun t => ?_
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hcomp := hbase.comp hlin
      refine hcomp.congr fun n => ?_
      dsimp only [ε, Function.comp_def]
      congr 1; ring
    let E : ℕ → Set Path := fun n => {f | ε n ≤ |f q - f (dn n)|}
    have hsum_fin : ∑' n : ℕ, ν (E n) ≠ ∞ := by
      have hper_n : ∀ n : ℕ, ν (E n) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n) := by
        intro n
        refine (htail (hdn_nn n) (hdn_le_q n) (hε_pos n)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hε_pow : (ε n) ^ (-α) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
          dsimp only [ε]
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          have hα0 : α ≠ 0 := by linarith
          field_simp [hα0]
        have hcomb : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
            ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hε_pow]
        calc
          C * ((q - dn n : ℚ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)
              ≤ C * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq_sub_dn n) hC_pos.le)
                  (Real.rpow_nonneg (by norm_num) _)
          _ = C * ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by ring
          _ = C * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n := by rw [hcomb]
      have hr_lt1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      have hsumm : Summable (fun n : ℕ => C * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n) :=
        (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt1).mul_left C
      have hlt : ∑' n : ℕ, ν (E n) < ∞ := by
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hper_n) ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC_pos.le (pow_nonneg (Real.rpow_nonneg (by norm_num) _) n)) hsumm]
        exact ENNReal.ofReal_lt_top
      exact hlt.ne
    have hbc := ae_eventually_notMem hsum_fin
    filter_upwards [hbc, hC.2.1] with f hf_ev hf_bdd
    have hbdd_dyad : BddAbove (Set.range (fun n => dyadicMax n f)) := by
      refine ⟨supOnUnit f, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact dyadicMax_le_supOnUnit hf_bdd.2 n
    have hfd_tend : Tendsto (fun n => f (dn n)) atTop (𝓝 (f q)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hf_ev
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hε_tend0.eventually (Iio_mem_nhds hδ))
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 : |f q - f (dn n)| < ε n := lt_of_not_ge (hN₁ n ((le_max_left _ _).trans hn))
      have h2 : ε n < δ := hN₂ n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq, abs_sub_comm]
      exact h1.trans h2
    have hle_each : ∀ n, f (dn n) ≤ ⨆ m : ℕ, dyadicMax m f := fun n =>
      (Finset.le_sup' (f := fun k => f (dyadicGrid n k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hjn_le n)))).trans (le_ciSup hbdd_dyad n)
    exact le_of_tendsto hfd_tend (Eventually.of_forall hle_each)
  have hall_q : ∀ᵐ f ∂ν, ∀ q : ℚ, 0 ≤ q → q ≤ 1 → f q ≤ ⨆ n : ℕ, dyadicMax n f := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 ≤ q ∧ q ≤ 1
    · exact (hper_q q hq.1 hq.2).mono fun f hf _ _ => hf
    · exact ae_of_all _ fun f h0 h1 => absurd ⟨h0, h1⟩ hq
  filter_upwards [hall_q, hC.2.1] with f hq_le hf_bdd
  apply le_antisymm
  · unfold supOnUnit
    refine csSup_le ⟨f 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
    exact hq_le q hq0 hq1
  · exact ciSup_le fun n => dyadicMax_le_supOnUnit hf_bdd.2 n

/-- Ottaviani maximal tail bound for `1 < α < 2`:
    there exist `C > 0` and `x₀ > 0` such that for all `x ≥ x₀`,
    `ν {f | 3 * x < supOnUnit f} ≤ ENNReal.ofReal (C * x ^ (-α))`. -/
theorem supOnUnit_tail_le_stable {α : ℝ} {ν : Measure Path}
    (hα1 : 1 < α) (hα2 : α < 2) (hC : CriticalLaw α ν) :
    ∃ C > 0, ∃ x₀ > 0, ∀ x ≥ x₀,
      ν {f | 3 * x < supOnUnit f} ≤ ENNReal.ofReal (C * x ^ (-α)) := by
  haveI : IsProbabilityMeasure ν := hC.1
  obtain ⟨C₁, hC₁_pos, htail⟩ := criticalLaw_stable_increment_tail hα1 hα2 hC
  -- Choose x₀ > 0 with C₁ * x₀^(-α) ≤ 1 / 2
  set x₀ : ℝ := max 1 ((2 * C₁) ^ (1 / α))
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsmall_x₀ : ∀ x ≥ x₀, C₁ * x ^ (-α) ≤ 1 / 2 := by
    intro x hx
    have hge : (2 * C₁) ^ (1 / α) ≤ x := (le_max_right _ _).trans hx
    have hpow : x ^ (-α) ≤ ((2 * C₁) ^ (1 / α)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hge (by linarith)
    have heval : ((2 * C₁) ^ (1 / α)) ^ (-α) = (2 * C₁)⁻¹ := by
      rw [← Real.rpow_mul (by positivity)]
      have hα0 : α ≠ 0 := by linarith
      rw [show 1 / α * -α = -1 by field_simp [hα0], Real.rpow_neg_one]
    rw [heval] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow hC₁_pos.le
    have h2 : C₁ * (2 * C₁)⁻¹ = 1 / 2 := by field_simp [hC₁_pos.ne']
    linarith
  refine ⟨2 * C₁, by positivity, x₀, hx₀_pos, fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
  have hf0_null : ν {f | f 0 ≠ 0} = 0 := ae_iff.mp (hC.2.1.mono fun _ h => h.1)
  -- For every n, ν {3*x < dyadicMax n f} ≤ 2 * ν {2*x ≤ |f 1 - f 0|} ≤ 2 * C₁ * x^(-α)
  have hdyad_n : ∀ n : ℕ, ν {f | 3 * x < dyadicMax n f} ≤ ENNReal.ofReal (2 * C₁ * x ^ (-α)) := by
    intro n
    set N : ℕ := 2 ^ n
    let pts : Fin (N + 1) → ℚ := fun i => dyadicGrid n i.1
    have hpts_mono : StrictMono pts := fun i j hij =>
      div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
    let X : Fin N → Path → ℝ := fun i f => f (pts i.succ) - f (pts i.castSucc)
    have hX_indep : iIndepFun X ν := hC.2.2.2 N pts hpts_mono (by simp [pts, dyadicGrid])
    have hX_meas : ∀ i : Fin N, Measurable (X i) := fun i =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    let S : ℕ → Path → ℝ := fun k f => f (dyadicGrid n k) - f 0
    have hS_sum : ∀ (k : ℕ) (hk : k ≤ N) (f : Path),
        S k f = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), X i f := by
      intro k hk f
      induction k with
      | zero => simp [S, dyadicGrid]
      | succ k ih =>
        have hsplit : Finset.univ.filter (fun i : Fin N => i.1 < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin N => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp), ← ih (Nat.le_of_succ_le hk)]
        simp only [S, X, pts, Fin.val_succ, Fin.val_castSucc]; ring
    let R : ℕ → Path → ℝ := fun k f => f 1 - f (dyadicGrid n k)
    have hR_sum : ∀ (k : ℕ) (hk : k ≤ N) (f : Path),
        R k f = ∑ i ∈ Finset.univ.filter (fun i : Fin N => k ≤ i.1), X i f := by
      intro k hk f
      have h1_eq : (1 : ℚ) = dyadicGrid n N := by
        unfold dyadicGrid; exact (div_self (by positivity : ((N : ℕ) : ℚ) ≠ 0)).symm
      have hcompl : Finset.univ.filter (fun i : Fin N => k ≤ i.1) =
          Finset.univ \ Finset.univ.filter (fun i : Fin N => i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
      rw [hcompl, Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
      have htot := hS_sum N le_rfl f
      have hfil : Finset.univ.filter (fun i : Fin N => i.1 < N) = Finset.univ := by ext i; simp
      rw [hfil] at htot
      rw [← htot, ← hS_sum k hk f]
      simp only [R, S, h1_eq]; ring
    let Tau : ℕ → Set Path := fun k => {f | (∀ j < k, S j f ≤ 3 * x) ∧ 3 * x < S k f}
    have hTau_meas : ∀ k, MeasurableSet (Tau k) := fun k => by
      have heq : Tau k = (⋂ j : ℕ, ⋂ (_ : j < k), {f : Path | S j f ≤ 3 * x}) ∩ {f : Path | 3 * x < S k f} := by
        ext f; simp [Tau]
      rw [heq]
      exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_pi_apply (dyadicGrid n j)).sub (measurable_pi_apply (0 : ℚ)))
          measurable_const).inter
        (measurableSet_lt measurable_const
          ((measurable_pi_apply (dyadicGrid n k)).sub (measurable_pi_apply (0 : ℚ))))
    have hTau_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ) Tau := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro f ha hb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact not_lt_of_ge (hb.1 a hlt) ha.2
      · exact not_lt_of_ge (ha.1 b hgt) hb.2
    -- For each 1 ≤ k ≤ N, ν (Tau k ∩ {x ≤ |R k|}) = ν (Tau k) * ν {x ≤ |R k|} ≤ ν (Tau k) * 2⁻¹
    have hTau_R : ∀ k : ℕ, 1 ≤ k → k ≤ N →
        ν (Tau k ∩ {f | x ≤ |R k f|}) ≤ ν (Tau k) * (2 : ℝ≥0∞)⁻¹ := by
      intro k _ hkN
      let A_set : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < k)
      let B_set : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => k ≤ i.1)
      have hdisj_AB : Disjoint A_set B_set := by
        rw [Finset.disjoint_left]; intro i hiA hiB
        simp only [A_set, B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
      have hind := hX_indep.indepFun_finset A_set B_set hdisj_AB hX_meas
      let U_A : Set (A_set → ℝ) :=
        {y | (∀ j < k, ∑ i : A_set, (if i.1.1 < j then y i else 0) ≤ 3 * x) ∧
             3 * x < ∑ i : A_set, y i}
      have hUA_meas : MeasurableSet U_A := by
        have hUA_eq : U_A = (⋂ j : ℕ, ⋂ (_ : j < k),
            {y : A_set → ℝ | (∑ i : A_set, (if i.1.1 < j then y i else 0)) ≤ 3 * x}) ∩
            {y : A_set → ℝ | 3 * x < ∑ i : A_set, y i} := by ext y; simp [U_A]
        rw [hUA_eq]
        refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_le (Finset.measurable_sum Finset.univ fun i _ =>
            if h : i.1.1 < j then by simpa [h] using measurable_pi_apply i else by simp [h])
            measurable_const).inter
          (measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i))
      have hTau_pre : Tau k = (fun f (i : A_set) => X i f) ⁻¹' U_A := by
        ext f; simp only [Tau, Set.mem_preimage, U_A, Set.mem_setOf_eq]
        have hsum_j : ∀ j ≤ k, ∑ i : A_set, (if i.1.1 < j then X i f else 0) = S j f := by
          intro j hjk
          rw [hS_sum j (hjk.trans hkN) f, Finset.sum_coe_sort A_set (fun i => if i.1 < j then X i f else 0),
            ← Finset.sum_filter]
          congr 1; ext i; simp only [A_set, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hsum_k : ∑ i : A_set, X i f = S k f := by
          rw [hS_sum k hkN f, Finset.sum_coe_sort A_set (fun i => X i f)]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by rw [hsum_j j hj.le]; exact h1 j hj, by rw [hsum_k]; exact h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by rw [← hsum_j j hj.le]; exact h1 j hj, by rw [← hsum_k]; exact h2⟩
      let U_B : Set (B_set → ℝ) := {y | x ≤ |∑ i : B_set, y i|}
      have hUB_meas : MeasurableSet U_B :=
        measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).abs
      have hR_pre : {f | x ≤ |R k f|} = (fun f (i : B_set) => X i f) ⁻¹' U_B := by
        ext f; simp only [Set.mem_preimage, U_B, Set.mem_setOf_eq]
        rw [hR_sum k hkN f, Finset.sum_coe_sort B_set (fun i => X i f)]
      rw [hTau_pre, hR_pre, hind.measure_inter_preimage_eq_mul _ _ hUA_meas hUB_meas, ← hTau_pre, ← hR_pre]
      refine mul_le_mul_right ?_ _
      have hdk_mem := dyadicGrid_mem_Icc hkN
      have htail_R := htail hdk_mem.1 hdk_mem.2 hx_pos
      have hle1 : ((1 - dyadicGrid n k : ℚ) : ℝ) ≤ 1 := by
        have : (0 : ℚ) ≤ dyadicGrid n k := hdk_mem.1
        have : (1 - dyadicGrid n k : ℚ) ≤ 1 := by linarith
        exact_mod_cast this
      have hbound_half : C₁ * ((1 - dyadicGrid n k : ℚ) : ℝ) * x ^ (-α) ≤ 1 / 2 := by
        have h1 : C₁ * ((1 - dyadicGrid n k : ℚ) : ℝ) * x ^ (-α) ≤ C₁ * x ^ (-α) := by
          have ha := mul_le_mul_of_nonneg_left hle1 hC₁_pos.le
          have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hx_pos.le (-α))
          linarith
        exact h1.trans (hsmall_x₀ x hx)
      exact htail_R.trans ((ENNReal.ofReal_le_ofReal hbound_half).trans_eq (by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]))
    -- Ottaviani step on each Tau k: ν (Tau k) ≤ 2 * ν (Tau k ∩ {2*x < f 1 - f 0})
    have hott_k : ∀ k ∈ Finset.Icc 1 N,
        ν (Tau k) ≤ 2 * ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) := by
      intro k hk
      have hsub_k : Tau k ⊆ (Tau k ∩ {f | 2 * x < f 1 - f 0}) ∪ (Tau k ∩ {f | x ≤ |R k f|}) := by
        intro f hf
        by_cases h1 : 2 * x < f 1 - f 0
        · exact Or.inl ⟨hf, h1⟩
        · right
          refine ⟨hf, ?_⟩
          have hSk : 3 * x < S k f := hf.2
          have hR_eq : R k f = (f 1 - f 0) - S k f := by simp [R, S]
          have hR_lt : R k f < -x := by linarith
          have : x < |R k f| := lt_of_lt_of_le (by linarith) (neg_le_abs _)
          exact this.le
      have hle : ν (Tau k) ≤ ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) + ν (Tau k) * (2 : ℝ≥0∞)⁻¹ := by
        calc
          ν (Tau k) ≤ ν ((Tau k ∩ {f | 2 * x < f 1 - f 0}) ∪ (Tau k ∩ {f | x ≤ |R k f|})) := measure_mono hsub_k
          _ ≤ ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) + ν (Tau k ∩ {f | x ≤ |R k f|}) := measure_union_le _ _
          _ ≤ ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) + ν (Tau k) * (2 : ℝ≥0∞)⁻¹ :=
                add_le_add le_rfl (hTau_R k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
      -- Multiply by 2: 2 * a ≤ 2 * b + a, and a < ∞ so a ≤ 2 * b!
      have hmul2 : 2 * ν (Tau k) ≤ 2 * ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) + ν (Tau k) := by
        have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
        calc
          2 * ν (Tau k) ≤ 2 * (ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) + ν (Tau k) * (2 : ℝ≥0∞)⁻¹) :=
                mul_le_mul_right hle 2
          _ = 2 * ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) + ν (Tau k) := by
                rw [mul_add]; congr 1
                rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, mul_one]
      rw [two_mul] at hmul2
      exact ENNReal.le_of_add_le_add_right (measure_ne_top ν _) hmul2
    -- Cover {3*x < dyadicMax n f} by ⋃ k ∈ Icc 1 N, Tau k ∪ {f 0 ≠ 0}
    have hsub_M : {f | 3 * x < dyadicMax n f} ⊆ (⋃ k ∈ Finset.Icc 1 N, Tau k) ∪ {f | f 0 ≠ 0} := by
      intro f hf
      by_cases h0 : f 0 = 0
      · left
        have hf' : 3 * x < (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun j => f (dyadicGrid n j)) := hf
        obtain ⟨k, hk, hfk⟩ := (Finset.lt_sup'_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).mp hf'
        classical
        have hex : ∃ k, k ≤ N ∧ 3 * x < S k f :=
          ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), by simpa [S, h0] using hfk⟩
        set k₀ := Nat.find hex
        have hk₀ := Nat.find_spec hex
        change k₀ ≤ N ∧ 3 * x < S k₀ f at hk₀
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra h
          have hz : k₀ = 0 := by omega
          have := hk₀.2; rw [hz] at this
          simp only [S, dyadicGrid, Nat.cast_zero, zero_div, sub_self] at this; linarith
        refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk₀_pos, hk₀.1⟩) ⟨fun j hj => ?_, hk₀.2⟩
        by_contra hgt; push Not at hgt
        exact Nat.find_min hex hj ⟨hj.le.trans hk₀.1, hgt⟩
      · exact Or.inr h0
    have hE_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ)
        (fun k => Tau k ∩ {f | 2 * x < f 1 - f 0}) := fun a ha b hb hab =>
      (hTau_disj ha hb hab).mono Set.inter_subset_left Set.inter_subset_left
    have hE_meas : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (Tau k ∩ {f | 2 * x < f 1 - f 0}) := fun k _ =>
      (hTau_meas k).inter (measurableSet_lt measurable_const
        ((measurable_pi_apply (1 : ℚ)).sub (measurable_pi_apply (0 : ℚ))))
    have hM_le : ν {f | 3 * x < dyadicMax n f} ≤ 2 * ν {f | x ≤ |f 1 - f 0|} := by
      calc
        ν {f | 3 * x < dyadicMax n f}
            ≤ ν (⋃ k ∈ Finset.Icc 1 N, Tau k) + ν {f | f 0 ≠ 0} :=
              (measure_mono hsub_M).trans (measure_union_le _ _)
        _ = ∑ k ∈ Finset.Icc 1 N, ν (Tau k) := by
              rw [hf0_null, add_zero, measure_biUnion_finset hTau_disj (fun k _ => hTau_meas k)]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, 2 * ν (Tau k ∩ {f | 2 * x < f 1 - f 0}) :=
              Finset.sum_le_sum hott_k
        _ = 2 * ν (⋃ k ∈ Finset.Icc 1 N, (Tau k ∩ {f | 2 * x < f 1 - f 0})) := by
              rw [← Finset.mul_sum, measure_biUnion_finset hE_disj hE_meas]
        _ ≤ 2 * ν {f | x ≤ |f 1 - f 0|} := by
              refine mul_le_mul_right (measure_mono ?_) 2
              intro f hf
              obtain ⟨_, _, _, h2x⟩ := Set.mem_iUnion₂.mp hf
              show x ≤ |f 1 - f 0|
              exact le_trans (by linarith [show 2 * x < f 1 - f 0 from h2x]) (le_abs_self (f 1 - f 0))
    have htail1 := htail (a := 0) (b := 1) le_rfl (by norm_num) hx_pos
    simp only [sub_zero, Rat.cast_one, mul_one] at htail1
    calc
      ν {f | 3 * x < dyadicMax n f}
          ≤ 2 * ν {f | x ≤ |f 1 - f 0|} := hM_le
      _ ≤ 2 * ENNReal.ofReal (C₁ * x ^ (-α)) := mul_le_mul_right htail1 2
      _ = ENNReal.ofReal (2 * C₁ * x ^ (-α)) := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  -- Pass to n → ∞ using supOnUnit = ⨆ n, dyadicMax n a.e.
  have hae_iff : ∀ᵐ f ∂ν, (3 * x < supOnUnit f) ↔ (∃ n : ℕ, 3 * x < dyadicMax n f) := by
    filter_upwards [supOnUnit_eq_iSup_dyadic_ae_stable hα1 hα2 hC, hC.2.1] with f hsup hbdd
    have hbdd_dyad : BddAbove (Set.range (fun n => dyadicMax n f)) := by
      refine ⟨supOnUnit f, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact dyadicMax_le_supOnUnit hbdd.2 n
    rw [hsup, lt_ciSup_iff hbdd_dyad]
  have hmeas_eq : ν {f | 3 * x < supOnUnit f} = ν (⋃ n : ℕ, {f | 3 * x < dyadicMax n f}) := by
    refine measure_congr ?_
    filter_upwards [hae_iff] with f hf
    change (3 * x < supOnUnit f) = (f ∈ ⋃ n : ℕ, {f | 3 * x < dyadicMax n f})
    simpa [Set.mem_iUnion] using propext hf
  rw [hmeas_eq]
  rw [Monotone.measure_iUnion (s := fun n => {f | 3 * x < dyadicMax n f})
    (fun m n hmn f hf => lt_of_lt_of_le hf (dyadicMax_mono f hmn))]
  exact iSup_le hdyad_n

end TruncationAndStableTails

section StableMoments

/-- For `1 < α < 2`, `k > 0`, and `0 < q < α`, any `CriticalLaw α ν` satisfies
    `Integrable (Mpower k q) ν ∧ 0 < criticalMoment ν k q`. -/
theorem criticalMoment_stable_props {α k q : ℝ} {ν : Measure Path}
    (hα1 : 1 < α) (hα2 : α < 2) (hk : 0 < k) (hq : 0 < q) (hqα : q < α)
    (hC : CriticalLaw α ν) :
    Integrable (Mpower k q) ν ∧ 0 < criticalMoment ν k q := by
  haveI : IsProbabilityMeasure ν := hC.1
  have hsup_ae := supOnUnit_eq_iSup_dyadic_ae_stable hα1 hα2 hC
  have hsup_aemeas : AEMeasurable supOnUnit ν :=
    (Measurable.iSup dyadicMax_measurable).aemeasurable.congr (hsup_ae.mono fun _ h => h.symm)
  have hsup_nn : 0 ≤ᵐ[ν] supOnUnit := by
    filter_upwards [hC.2.1] with f hf
    have h0 : f 0 ≤ supOnUnit f := le_csSup hf.2 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    show 0 ≤ supOnUnit f
    linarith [hf.1]
  -- 1. Integrability of Mpower k q via layercake + supOnUnit_tail_le_stable
  obtain ⟨C_tail, hC_tail, x₀, hx₀, hsup_tail⟩ := supOnUnit_tail_le_stable hα1 hα2 hC
  have hsup_q_fin : ∫⁻ f : Path, ENNReal.ofReal ((supOnUnit f) ^ q) ∂ν < ∞ := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν hsup_nn hsup_aemeas hq]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    set r₀ : ℝ := 3 * x₀
    have hr₀ : 0 < r₀ := by positivity
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) r₀ ∪ Set.Ioi r₀ := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h : t ≤ r₀; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_trans hr₀ ht
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r₀) (Set.Ioi r₀) := by
      rw [Set.disjoint_left]; intro t h1 h2; exact not_le_of_gt h2 h1.2
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · -- On (0, r₀], bounded by ∫_0^{r₀} t^(q-1) dt < ∞
      have hint_low : IntegrableOn (fun t : ℝ => t ^ (q - 1)) (Set.Ioc (0 : ℝ) r₀) volume := by
        have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := r₀) (r := q - 1) (by linarith)
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le] at h1
      have hle : ∫⁻ t in Set.Ioc (0 : ℝ) r₀, ν {a | t < supOnUnit a} * ENNReal.ofReal (t ^ (q - 1)) ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) r₀, ENNReal.ofReal (t ^ (q - 1)) := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t _ => ?_)
        calc
          ν {a | t < supOnUnit a} * ENNReal.ofReal (t ^ (q - 1))
              ≤ 1 * ENNReal.ofReal (t ^ (q - 1)) := mul_le_mul' prob_le_one le_rfl
          _ = ENNReal.ofReal (t ^ (q - 1)) := one_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_low
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _)] at hle
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    · -- On (r₀, ∞), bounded by ∫_{r₀}^∞ C_tail * 3^α * t^(q - α - 1) dt < ∞
      set K : ℝ := C_tail * (3 : ℝ) ^ α
      have hK_nn : 0 ≤ K := by positivity
      have hint_hi : IntegrableOn (fun t : ℝ => K * t ^ (q - α - 1)) (Set.Ioi r₀) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hr₀).const_mul K
      have hle : ∫⁻ t in Set.Ioi r₀, ν {a | t < supOnUnit a} * ENNReal.ofReal (t ^ (q - 1)) ≤
          ∫⁻ t in Set.Ioi r₀, ENNReal.ofReal (K * t ^ (q - α - 1)) := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
        have ht0 : 0 < t := lt_trans hr₀ ht
        have hx_ge : x₀ ≤ t / 3 := by
          have ht' : 3 * x₀ < t := ht
          linarith
        have htail_t := hsup_tail (t / 3) hx_ge
        rw [show 3 * (t / 3) = t by ring] at htail_t
        have hdiv : (t / 3) ^ (-α) = (3 : ℝ) ^ α * t ^ (-α) := by
          rw [Real.div_rpow ht0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            div_inv_eq_mul, mul_comm]
        rw [hdiv] at htail_t
        have hpow : t ^ (-α) * t ^ (q - 1) = t ^ (q - α - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc
          ν {a | t < supOnUnit a} * ENNReal.ofReal (t ^ (q - 1))
              ≤ ENNReal.ofReal (C_tail * ((3 : ℝ) ^ α * t ^ (-α))) * ENNReal.ofReal (t ^ (q - 1)) :=
                mul_le_mul' htail_t le_rfl
          _ = ENNReal.ofReal (C_tail * ((3 : ℝ) ^ α * t ^ (-α)) * t ^ (q - 1)) :=
                (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal (K * t ^ (q - α - 1)) := by
                congr 1
                calc
                  C_tail * ((3 : ℝ) ^ α * t ^ (-α)) * t ^ (q - 1)
                      = K * (t ^ (-α) * t ^ (q - 1)) := by dsimp only [K]; ring
                  _ = K * t ^ (q - α - 1) := by rw [hpow]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_hi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg hK_nn (Real.rpow_nonneg (lt_trans hr₀ ht).le _))] at hle
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hMp_aemeas : AEStronglyMeasurable (Mpower k q) ν :=
    ((hsup_aemeas.div_const k).pow_const q).aestronglyMeasurable
  have hMp_nn : 0 ≤ᵐ[ν] Mpower k q :=
    hsup_nn.mono fun f hf => Real.rpow_nonneg (div_nonneg hf hk.le) q
  have hMp_int : Integrable (Mpower k q) ν := by
    refine ⟨hMp_aemeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hMp_nn]
    have hscale : ∫⁻ f : Path, ENNReal.ofReal (Mpower k q f) ∂ν =
        ENNReal.ofReal ((k ^ q)⁻¹) * ∫⁻ f : Path, ENNReal.ofReal ((supOnUnit f) ^ q) ∂ν := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (hsup_nn.mono fun f hf => ?_)
      dsimp only [Mpower]
      rw [Real.div_rpow hf hk.le, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hk.le q))]
    rw [hscale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsup_q_fin
  -- 2. Integrability and zero mean of f 1 under ν
  obtain ⟨C_inc, hC_inc, hinc_tail⟩ := criticalLaw_stable_increment_tail hα1 hα2 hC
  have hf1_int : Integrable (fun f : Path => f 1) ν := by
    have hf1_ae : (fun f : Path => |f 1|) =ᵐ[ν] (fun f : Path => |f 1 - f 0|) :=
      hC.2.1.mono fun f hf => by simp [hf.1]
    have hfin : ∫⁻ f : Path, ENNReal.ofReal |f 1 - f 0| ∂ν < ∞ := by
      have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul ν
        (ae_of_all _ fun f : Path => abs_nonneg (f 1 - f 0))
        ((measurable_pi_apply (1 : ℚ)).sub (measurable_pi_apply (0 : ℚ))).abs.aemeasurable
        (by norm_num : (0 : ℝ) < 1)
      have h1 : ∀ f : Path, |f 1 - f 0| ^ (1 : ℝ) = |f 1 - f 0| := fun _ => Real.rpow_one _
      simp_rw [h1] at hlayer
      rw [hlayer]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
        · rintro (⟨ht, _⟩ | ht); exact ht; linarith
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
        rw [Set.disjoint_left]; intro t h1 h2; exact not_le_of_gt h2 h1.2
      rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · have hle : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν {a | t < |a 1 - a 0|} * ENNReal.ofReal (t ^ ((1 : ℝ) - 1)) ≤
            ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun t _ => ?_)
          simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
          exact prob_le_one
        rw [setLIntegral_const, Real.volume_Ioc] at hle
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.one_lt_top ENNReal.ofReal_lt_top)
      · have hint_t : IntegrableOn (fun t : ℝ => C_inc * t ^ (-α)) (Set.Ioi (1 : ℝ)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C_inc
        have hle : ∫⁻ t in Set.Ioi (1 : ℝ), ν {a | t < |a 1 - a 0|} * ENNReal.ofReal (t ^ ((1 : ℝ) - 1)) ≤
            ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (C_inc * t ^ (-α)) := by
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
          simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
          have hsub : {a : Path | t < |a 1 - a 0|} ⊆ {a : Path | t ≤ |a 1 - a 0|} :=
            fun a ha => le_of_lt (show t < |a 1 - a 0| from ha)
          have ht_bound := hinc_tail (a := 0) (b := 1) le_rfl (by norm_num) (lt_trans zero_lt_one ht)
          simp only [sub_zero, Rat.cast_one, mul_one] at ht_bound
          exact (measure_mono hsub).trans ht_bound
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
            mul_nonneg hC_inc.le (Real.rpow_nonneg (lt_trans zero_lt_one ht).le _))] at hle
        exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hf1_fin : ∫⁻ f : Path, ‖f 1‖ₑ ∂ν < ∞ := by
      have heq : (fun f : Path => ‖f 1‖ₑ) =ᵐ[ν] (fun f : Path => ENNReal.ofReal |f 1 - f 0|) := by
        filter_upwards [hf1_ae] with f hf
        rw [← ofReal_norm, Real.norm_eq_abs, hf]
      rw [lintegral_congr_ae heq]
      exact hfin
    exact ⟨(measurable_pi_apply (1 : ℚ)).aestronglyMeasurable, hf1_fin⟩
  have hf1_mean0 : ∫ f : Path, f 1 ∂ν = 0 := by
    -- Differentiate charFun at 0 along u_n = 1 / (n + 1) → 0⁺
    let un : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hun_pos : ∀ n, 0 < un n := fun n => by positivity
    have hun_tend0 : Tendsto un atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let F_n : ℕ → Path → ℂ := fun n f =>
      (Complex.exp (((un n * f 1 : ℝ) : ℂ) * Complex.I) - 1) / (un n : ℂ)
    have hFn_meas : ∀ n, AEStronglyMeasurable (F_n n) ν := fun n => by
      have hm : Measurable (fun f : Path => ((un n * f 1 : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_pi_apply 1))).mul measurable_const
      exact (((Complex.continuous_exp.measurable.comp hm).sub measurable_const).div_const _).aestronglyMeasurable
    have hFn_bound : ∀ n, ∀ᵐ f ∂ν, ‖F_n n f‖ ≤ 2 * |f 1| := fun n => ae_of_all _ fun f => by
      dsimp only [F_n]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hun_pos n)]
      have h1 := norm_exp_I_sub_one_le_abs (un n * f 1)
      rw [abs_mul, abs_of_pos (hun_pos n)] at h1
      have h2 : 2 * (un n * |f 1|) / un n = 2 * |f 1| := by field_simp [(hun_pos n).ne']
      calc
        ‖Complex.exp (((un n * f 1 : ℝ) : ℂ) * Complex.I) - 1‖ / un n
            ≤ 2 * (un n * |f 1|) / un n := div_le_div_of_nonneg_right h1 (hun_pos n).le
        _ = 2 * |f 1| := h2
    have hFn_lim : ∀ᵐ f ∂ν, Tendsto (fun n => F_n n f) atTop (𝓝 (((f 1 : ℝ) : ℂ) * Complex.I)) :=
      ae_of_all _ fun f => by
        -- HasDerivAt (fun u : ℝ => Complex.exp (((u * f 1 : ℝ) : ℂ) * I)) (↑(f 1) * I) 0
        have hderiv : HasDerivAt (fun u : ℝ => Complex.exp (((u * f 1 : ℝ) : ℂ) * Complex.I))
            (((f 1 : ℝ) : ℂ) * Complex.I) 0 := by
          have hlin : HasDerivAt (fun u : ℝ => ((u * f 1 : ℝ) : ℂ) * Complex.I)
              (((f 1 : ℝ) : ℂ) * Complex.I) 0 := by
            have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
            have h2 := h1.mul_const (((f 1 : ℝ) : ℂ) * Complex.I)
            have heq : (fun u : ℝ => (u : ℂ) * (((f 1 : ℝ) : ℂ) * Complex.I)) =
                fun u : ℝ => ((u * f 1 : ℝ) : ℂ) * Complex.I := by
              ext u; simp [Complex.ofReal_mul, mul_assoc]
            rw [heq, one_mul] at h2
            exact h2
          have hexp := hlin.cexp
          simpa using hexp
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hun_tend0
            (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hun_pos n).ne'))
        refine hslope.congr fun n => ?_
        simp only [Function.comp_def, F_n]
        rw [slope_def_module]
        simp [Complex.real_smul, div_eq_inv_mul]
    have hdom_int : Integrable (fun f : Path => 2 * |f 1|) ν := hf1_int.abs.const_mul 2
    have hlim_int : Tendsto (fun n => ∫ f : Path, F_n n f ∂ν) atTop
        (𝓝 (∫ f : Path, (((f 1 : ℝ) : ℂ) * Complex.I) ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun f => 2 * |f 1|) hFn_meas hdom_int hFn_bound hFn_lim
    -- On the other hand, ∫ F_n = (exp(characteristicExponent α (un n)) - 1) / un n → 0
    have hFn_eq : ∀ n, ∫ f : Path, F_n n f ∂ν =
        (Complex.exp (characteristicExponent α (un n)) - 1) / (un n : ℂ) := by
      intro n
      have h1 : ∫ f : Path, Complex.exp (((un n * f 1 : ℝ) : ℂ) * Complex.I) ∂ν =
          Complex.exp (characteristicExponent α (un n)) := by
        have hae : (fun f : Path => Complex.exp (((un n * f 1 : ℝ) : ℂ) * Complex.I)) =ᵐ[ν]
            (fun f : Path => Complex.exp (((un n * (f 1 - f 0) : ℝ) : ℂ) * Complex.I)) :=
          hC.2.1.mono fun f hf => by simp [hf.1]
        rw [integral_congr_ae hae, hC.2.2.1 0 1 le_rfl (by norm_num) (un n)]
        simp
      have hint_exp : Integrable (fun f : Path => Complex.exp (((un n * f 1 : ℝ) : ℂ) * Complex.I)) ν :=
        Integrable.of_bound
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul (measurable_pi_apply 1))).mul measurable_const)).aestronglyMeasurable
          1 (ae_of_all _ fun f => by rw [Complex.norm_exp_ofReal_mul_I])
      simp only [F_n]
      rw [integral_div, integral_sub hint_exp (integrable_const (1 : ℂ)),
        integral_const, probReal_univ, one_smul, h1]
    have hlim_zero : Tendsto (fun n => ∫ f : Path, F_n n f ∂ν) atTop (𝓝 0) := by
      simp_rw [hFn_eq]
      set C₀ : ℝ := α / (2 - α) + 2 + α / (α - 1)
      have hnorm0 : Tendsto (fun n => ‖(Complex.exp (characteristicExponent α (un n)) - 1) / (un n : ℂ)‖)
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun n => 3 * C₀ * (un n) ^ (α - 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => t ^ (α - 1)) (𝓝 0) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ α - 1)).tendsto 0
            rwa [Real.zero_rpow (by linarith)] at hc
          have h2 := (h1.comp hun_tend0).const_mul (3 * C₀)
          rwa [mul_zero] at h2
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdom
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hun_pos n)]
        have hce := characteristicExponent_stable_bounds hα1 hα2 (un n)
        have h1 := norm_exp_sub_one_le_of_re_nonpos hce.2.1
        have hu_abs : |un n| = un n := abs_of_pos (hun_pos n)
        have hdiv : (un n) ^ α / un n = (un n) ^ (α - 1) := by
          have h := Real.rpow_add (hun_pos n) (α - 1) 1
          rw [Real.rpow_one, show α - 1 + 1 = α by ring] at h
          rw [h, mul_div_cancel_right₀ _ (hun_pos n).ne']
        calc
          ‖Complex.exp (characteristicExponent α (un n)) - 1‖ / un n
              ≤ 3 * (C₀ * |un n| ^ α) / un n :=
                div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hce.2.2 (by norm_num))) (hun_pos n).le
          _ = 3 * C₀ * ((un n) ^ α / un n) := by rw [hu_abs]; ring
          _ = 3 * C₀ * (un n) ^ (α - 1) := by rw [hdiv]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have heq_lim : ∫ f : Path, (((f 1 : ℝ) : ℂ) * Complex.I) ∂ν = 0 :=
      tendsto_nhds_unique hlim_int hlim_zero
    rw [integral_mul_const] at heq_lim
    have hofR : (∫ f : Path, ((f 1 : ℝ) : ℂ) ∂ν) = 0 :=
      (mul_eq_zero.mp heq_lim).resolve_right Complex.I_ne_zero
    have hcomm : ((∫ f : Path, f 1 ∂ν : ℝ) : ℂ) = ∫ f : Path, ((f 1 : ℝ) : ℂ) ∂ν :=
      (Complex.ofRealCLM.integral_comp_comm hf1_int).symm
    exact Complex.ofReal_eq_zero.mp (hcomm.trans hofR)
  -- 3. Strict positivity of criticalMoment ν k q
  have hcm_nn : 0 ≤ criticalMoment ν k q := integral_nonneg_of_ae hMp_nn
  have hcm_ne0 : criticalMoment ν k q ≠ 0 := by
    intro hzero
    have hMp_zero : Mpower k q =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hMp_nn hMp_int).mp hzero
    have hf1_nonpos : ∀ᵐ f ∂ν, f 1 ≤ 0 := by
      filter_upwards [hMp_zero, hsup_nn, hC.2.1] with f hf_z hf_nn hf_bdd
      have hsup0 : supOnUnit f = 0 := by
        by_contra hne
        have hpos : 0 < supOnUnit f := lt_of_le_of_ne hf_nn (Ne.symm hne)
        have hMp_pos : 0 < Mpower k q f := Real.rpow_pos_of_pos (div_pos hpos hk) q
        change Mpower k q f = 0 at hf_z
        linarith
      have hle : f 1 ≤ supOnUnit f := le_csSup hf_bdd.2 ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
      linarith
    have hf1_zero : (fun f : Path => f 1) =ᵐ[ν] 0 := by
      have hneg_nn : 0 ≤ᵐ[ν] (fun f : Path => -f 1) := hf1_nonpos.mono fun f hf => by show 0 ≤ -f 1; linarith
      have hneg_int : Integrable (fun f : Path => -f 1) ν := hf1_int.neg
      have hneg_zero : ∫ f : Path, (-f 1) ∂ν = 0 := by rw [integral_neg, hf1_mean0, neg_zero]
      have hae_neg := (integral_eq_zero_iff_of_nonneg_ae hneg_nn hneg_int).mp hneg_zero
      exact hae_neg.mono fun f hf => by
        change -f 1 = 0 at hf
        show f 1 = 0
        linarith
    have hchar1 : Complex.exp (characteristicExponent α 1) = 1 := by
      have h1 := hC.2.2.1 0 1 le_rfl (by norm_num) 1
      simp only [sub_zero, Rat.cast_one, Complex.ofReal_one, one_mul] at h1
      have hae1 : (fun f : Path => Complex.exp (((f 1 - f 0 : ℝ) : ℂ) * Complex.I)) =ᵐ[ν] (fun _ => (1 : ℂ)) := by
        filter_upwards [hf1_zero, hC.2.1] with f hf1 hf0
        change f 1 = 0 at hf1
        simp [hf1, hf0.1]
      rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul] at h1
      exact h1.symm
    have hnorm1 : Real.exp (characteristicExponent α 1).re = 1 := by
      have := congrArg norm hchar1
      simpa [Complex.norm_exp] using this
    have hre_neg := characteristicExponent_re_one_neg hα1 hα2
    have hlt1 : Real.exp (characteristicExponent α 1).re < 1 := Real.exp_lt_one_iff.mpr hre_neg
    linarith
  exact ⟨hMp_int, lt_of_le_of_ne hcm_nn (Ne.symm hcm_ne0)⟩

/-- Unified critical moment finiteness and positivity for ALL `α > 1` (covers both `1 < α < 2`
    and `2 ≤ α`, directly discharging the moment conjunct of `Challenge.integerTails`). -/
theorem criticalMoment_props_all {α k q : ℝ} {ν : Measure Path}
    (hα : 1 < α) (hk : 0 < k) (hq : 0 < q) (hq_lt : α < 2 → q < α)
    (hC : CriticalLaw α ν) :
    Integrable (Mpower k q) ν ∧ 0 < criticalMoment ν k q := by
  by_cases h2 : α < 2
  · exact criticalMoment_stable_props hα h2 hk hq (hq_lt h2) hC
  · have h := criticalMoment_gaussian_props (not_lt.mp h2) hk hq hC
    exact ⟨h.1, h.2.2⟩

/-- Exact discharge of the `integerTails` moment conjunct:
    for `s > k ≥ 1`, `m = s - k`, `β = α - 1`, `p = m * β`, `q = min α 2 * p`,
    whenever `p < 1 ∨ m = 1`, `Integrable (Mpower k q) ν ∧ 0 < criticalMoment ν k q`. -/
theorem integerTails_criticalMoment_conjunct {s k : ℕ} {α : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hC : CriticalLaw α ν) :
    let m := s - k
    let β := α - 1
    let p := (m : ℝ) * β
    let q := min α 2 * p
    p < 1 ∨ m = 1 → Integrable (Mpower k q) ν ∧ 0 < criticalMoment ν k q := by
  intro m β p q hcond
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hp_pos : 0 < p := mul_pos (by exact_mod_cast hm_pos) hβ_pos
  have hq_pos : 0 < q := mul_pos (lt_min (by linarith) (by norm_num)) hp_pos
  refine criticalMoment_props_all hα (by exact_mod_cast hk) hq_pos ?_ hC
  intro hα2
  have hmin : min α 2 = α := min_eq_left hα2.le
  dsimp only [q]; rw [hmin]
  rcases hcond with hp1 | hm1
  · nlinarith
  · have hp_lt1 : p < 1 := by
      dsimp only [p, β]; rw [hm1]; push_cast; linarith
    nlinarith

end StableMoments

#print axioms characteristicExponent_stable_bounds
#print axioms characteristicExponent_re_one_neg
#print axioms tail_le_charFun_integral
#print axioms criticalLaw_stable_increment_tail
#print axioms supOnUnit_eq_iSup_dyadic_ae_stable
#print axioms supOnUnit_tail_le_stable
#print axioms criticalMoment_stable_props
#print axioms criticalMoment_props_all
#print axioms integerTails_criticalMoment_conjunct

end

end FossHalfLoad
