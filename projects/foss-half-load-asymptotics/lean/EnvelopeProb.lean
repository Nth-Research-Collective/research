import TailBounds
import EnvelopePath
import RankComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section ElementaryExpBounds

/-- For all `z ≥ 0`, `exp z - 1 - z ≤ (z^2 / 2) * exp z`. -/
lemma exp_sub_one_sub_le_half_sq_mul_exp {z : ℝ} (hz : 0 ≤ z) :
    Real.exp z - 1 - z ≤ (z ^ (2 : ℕ) / 2) * Real.exp z := by
  -- Show f(t) = t^2 / 2 - (1 - (1 + t) * exp(-t)) is nondecreasing on [0, ∞)
  let f : ℝ → ℝ := fun t => t ^ (2 : ℕ) / 2 - 1 + (1 + t) * Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t * (1 - Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2 : ℕ) / 2 - 1) t t := by
      have h := ((hasDerivAt_pow 2 t).div_const 2).sub_const 1
      have hd : (((2 : ℕ) : ℝ) * t ^ (2 - 1)) / 2 = t := by norm_num
      rwa [hd] at h
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) * Real.exp (-t)) (-t * Real.exp (-t)) t := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have h := ha.mul hb
      have hd : 1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t)) = -t * Real.exp (-t) := by ring
      rwa [hd] at h
    have h := h1.add h2
    have hd : t + -t * Real.exp (-t) = t * (1 - Real.exp (-t)) := by ring
    rwa [hd] at h
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [(hf_deriv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg ht0 (by linarith)
  have hf0 : f 0 = 0 := by simp [f]
  have hfz : 0 ≤ f z := hf0 ▸ hmono Set.self_mem_Ici hz hz
  have hmul : 0 ≤ Real.exp z * f z := mul_nonneg (Real.exp_pos z).le hfz
  have hexp_eq : Real.exp z * f z = (z ^ (2 : ℕ) / 2) * Real.exp z - (Real.exp z - 1 - z) := by
    simp only [f]
    have hcancel : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp z * (z ^ (2 : ℕ) / 2 - 1 + (1 + z) * Real.exp (-z))
          = (z ^ (2 : ℕ) / 2) * Real.exp z - Real.exp z + (1 + z) * (Real.exp z * Real.exp (-z)) := by
            ring
      _ = (z ^ (2 : ℕ) / 2) * Real.exp z - (Real.exp z - 1 - z) := by rw [hcancel]; ring
  linarith

/-- For all `z ≥ 0` and `b ∈ [1, 2]`, `exp z - 1 - z ≤ z^b * exp z`. -/
lemma exp_sub_one_sub_le_rpow_mul_exp {z b : ℝ} (hz : 0 ≤ z) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    Real.exp z - 1 - z ≤ z ^ b * Real.exp z := by
  by_cases hz1 : z ≤ 1
  · have h1 := exp_sub_one_sub_le_half_sq_mul_exp hz
    have h2 : z ^ (2 : ℕ) / 2 ≤ z ^ (2 : ℕ) := by nlinarith [sq_nonneg z]
    have h3 : z ^ (2 : ℕ) ≤ z ^ b := by
      rcases eq_or_lt_of_le hz with rfl | hz0
      · rw [zero_pow (by norm_num), Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast z 2]
        exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by norm_num; exact hb2)
    have h4 : (z ^ (2 : ℕ) / 2) * Real.exp z ≤ z ^ b * Real.exp z :=
      mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos z).le
    exact h1.trans h4
  · push Not at hz1
    have h1 : 1 ≤ z ^ b := Real.one_le_rpow hz1.le (by linarith)
    have h2 : Real.exp z ≤ z ^ b * Real.exp z := by
      simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos z).le
    linarith

/-- For all `u ≥ 0`, `0 ≤ exp(-u) - 1 + u ≤ min u (u^2 / 2)`. -/
lemma exp_neg_sub_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - 1 + u ∧
    Real.exp (-u) - 1 + u ≤ u ∧
    Real.exp (-u) - 1 + u ≤ u ^ (2 : ℕ) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (-u)]
  · linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
  · let g : ℝ → ℝ := fun t => t ^ (2 : ℕ) / 2 - (Real.exp (-t) - 1 + t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t + Real.exp (-t) - 1) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => t ^ (2 : ℕ) / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        have hd : (((2 : ℕ) : ℝ) * t ^ (2 - 1)) / 2 = t := by norm_num
        rwa [hd] at h
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t) - 1 + t) (-Real.exp (-t) + 1) t := by
        have ha : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        exact (ha.sub_const 1).add (hasDerivAt_id t)
      have h := h1.sub h2
      have hd : t - (-Real.exp (-t) + 1) = t + Real.exp (-t) - 1 := by ring
      rwa [hd] at h
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      · exact (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      · intro t _
        rw [(hg_deriv t).deriv]
        linarith [Real.add_one_le_exp (-t)]
    have hg0 : g 0 = 0 := by simp [g]
    have hgu : 0 ≤ g u := hg0 ▸ hmono Set.self_mem_Ici hu hu
    simp only [g] at hgu
    linarith

end ElementaryExpBounds

section MomentAndMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under `RegularServiceTail α (tail μ (B 0))`, every moment of order `1 < b < α` is finite. -/
theorem integrable_rpow_service {A B : ℤ → Ω → ℝ} {ρ α b : ℝ}
    (hb1 : 1 < b) (hbα : b < α)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    Integrable (fun ω => (B 0 ω) ^ b) μ := by
  have hb0 : 0 < b := by linarith
  have hα0 : 0 < α := by linarith
  have hm : Measurable (fun ω => (B 0 ω) ^ b) := (hQ.measurableB 0).pow_const b
  have hnn : 0 ≤ᵐ[μ] (fun ω => (B 0 ω) ^ b) :=
    (hQ.nonnegativeB 0).mono fun ω h => Real.rpow_nonneg h b
  -- Use layercake to prove ∫⁻ ω, ofReal ((B 0 ω)^b) < ∞
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ (hQ.nonnegativeB 0)
    (hQ.measurableB 0).aemeasurable hb0
  have hζ : 0 < (α - b) / 2 := by linarith
  obtain ⟨x₀, hx₀, _, _, C₂, hC₂, hpot⟩ :=
    regularServiceTail_potter_ge_one hα0 (tail_antitone μ (B 0)) hF hζ
  obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
  have hFx₀_pos : 0 < tail μ (B 0) x₀ := lt_of_lt_of_le hFx₁ (tail_antitone μ (B 0) hx₁)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) x₀ ∪ Set.Ioi x₀ := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ x₀; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_trans hx₀ ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x₀) (Set.Ioi x₀) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_le_of_gt h2 h1.2
  have hlt_top : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < B 0 a} * ENNReal.ofReal (t ^ (b - 1)) < ∞ := by
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    apply ENNReal.add_lt_top.mpr
    constructor
    · -- On (0, x₀], integrand ≤ x₀^(b-1)
      have hle : ∫⁻ t in Set.Ioc (0 : ℝ) x₀, μ {a | t < B 0 a} * ENNReal.ofReal (t ^ (b - 1)) ≤
          ∫⁻ _ in Set.Ioc (0 : ℝ) x₀, ENNReal.ofReal (x₀ ^ (b - 1)) := by
        refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun t ht => ?_)
        have h1 : μ {a | t < B 0 a} ≤ 1 := prob_le_one
        have h2 : t ^ (b - 1) ≤ x₀ ^ (b - 1) :=
          Real.rpow_le_rpow ht.1.le ht.2 (by linarith)
        calc
          μ {a | t < B 0 a} * ENNReal.ofReal (t ^ (b - 1))
              ≤ 1 * ENNReal.ofReal (x₀ ^ (b - 1)) :=
                mul_le_mul' h1 (ENNReal.ofReal_le_ofReal h2)
          _ = ENNReal.ofReal (x₀ ^ (b - 1)) := one_mul _
      rw [setLIntegral_const, Real.volume_Ioc] at hle
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    · -- On (x₀, ∞), bounded by C * t^(-1 - (α - b)/2)
      set K := C₂ * tail μ (B 0) x₀ * x₀ ^ (α - (α - b) / 2)
      have hK_nn : 0 ≤ K := by positivity
      have hint_tail : IntegrableOn (fun t : ℝ => K * t ^ (-1 - (α - b) / 2)) (Set.Ioi x₀) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - (α - b) / 2 < -1) hx₀).const_mul K
      have hle : ∫⁻ t in Set.Ioi x₀, μ {a | t < B 0 a} * ENNReal.ofReal (t ^ (b - 1)) ≤
          ∫⁻ t in Set.Ioi x₀, ENNReal.ofReal (K * t ^ (-1 - (α - b) / 2)) := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
        have ht0 : 0 < t := lt_trans hx₀ ht
        have hu : 1 ≤ t / x₀ := (one_le_div hx₀).mpr ht.le
        have h2 := (hpot x₀ le_rfl (t / x₀) hu).2
        have hmul : t / x₀ * x₀ = t := div_mul_cancel₀ t hx₀.ne'
        rw [hmul, div_le_iff₀ hFx₀_pos] at h2
        rw [Real.div_rpow ht0.le hx₀.le] at h2
        have hneg : x₀ ^ (-α + (α - b) / 2) = (x₀ ^ (α - (α - b) / 2))⁻¹ := by
          rw [← Real.rpow_neg hx₀.le]; congr 1; ring
        rw [hneg, div_inv_eq_mul] at h2
        have hF_le : tail μ (B 0) t ≤ K * t ^ (-α + (α - b) / 2) := by
          simp only [K]; linarith
        have hmu_eq : μ {a | t < B 0 a} = ENNReal.ofReal (tail μ (B 0) t) := by
          unfold tail; exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
        rw [hmu_eq, ← ENNReal.ofReal_mul (show 0 ≤ tail μ (B 0) t from ENNReal.toReal_nonneg)]
        apply ENNReal.ofReal_le_ofReal
        have hpow : t ^ (-α + (α - b) / 2) * t ^ (b - 1) = t ^ (-1 - (α - b) / 2) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc
          tail μ (B 0) t * t ^ (b - 1)
              ≤ (K * t ^ (-α + (α - b) / 2)) * t ^ (b - 1) :=
                mul_le_mul_of_nonneg_right hF_le (Real.rpow_nonneg ht0.le _)
          _ = K * (t ^ (-α + (α - b) / 2) * t ^ (b - 1)) := by ring
          _ = K * t ^ (-1 - (α - b) / 2) := by rw [hpow]
      have hfin : ∫⁻ t in Set.Ioi x₀, ENNReal.ofReal (K * t ^ (-1 - (α - b) / 2)) < ∞ := by
        have hnn_k : 0 ≤ᵐ[volume.restrict (Set.Ioi x₀)] (fun t : ℝ => K * t ^ (-1 - (α - b) / 2)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg hK_nn (Real.rpow_nonneg (lt_trans hx₀ ht).le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_tail hnn_k]
        exact ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt hle hfin
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, hlayer]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_top

/-- Truncated exponential MGF bound (`foundations.tex` Lemma 1):
    for `Y = B_0 * 1_{B_0 ≤ M}`, `E[exp(θ Y)] ≤ exp(θ ρ + θ^b exp(θ M) E[B_0^b])`. -/
theorem mgf_truncated_service {A B : ℤ → Ω → ℝ} {ρ b θ M : ℝ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (hQ : QueueInput μ A B ρ)
    (hBb : Integrable (fun ω => (B 0 ω) ^ b) μ) :
    let Y := Set.indicator {ω | B 0 ω ≤ M} (B 0)
    ∫ ω, Real.exp (θ * Y ω) ∂μ ≤
      Real.exp (θ * ρ + θ ^ b * Real.exp (θ * M) * ∫ ω, (B 0 ω) ^ b ∂μ) := by
  intro Y
  have hm_B : Measurable (B 0) := hQ.measurableB 0
  have hs_M : MeasurableSet {ω | B 0 ω ≤ M} := measurableSet_le hm_B measurable_const
  have hm_Y : Measurable Y := hm_B.indicator hs_M
  have hY_int : Integrable (fun ω => Real.exp (θ * Y ω)) μ := by
    refine Integrable.of_bound (measurable_const.mul hm_Y |>.exp).aestronglyMeasurable
      (Real.exp (θ * M)) ?_
    filter_upwards [hQ.nonnegativeB 0] with ω hB0
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    by_cases h : ω ∈ {ω | B 0 ω ≤ M}
    · simp only [Y, Set.indicator_of_mem h]
      exact mul_le_mul_of_nonneg_left h hθ
    · simp only [Y, Set.indicator_of_notMem h, mul_zero]
      exact mul_nonneg hθ hM
  let rhs : Ω → ℝ := fun ω => 1 + θ * B 0 ω + θ ^ b * Real.exp (θ * M) * (B 0 ω) ^ b
  have hrhs_int : Integrable rhs μ :=
    ((integrable_const 1).add (hQ.integrableB.const_mul θ)).add
      (hBb.const_mul (θ ^ b * Real.exp (θ * M)))
  have hpt : ∀ᵐ ω ∂μ, Real.exp (θ * Y ω) ≤ rhs ω := by
    filter_upwards [hQ.nonnegativeB 0] with ω hB0
    have hY_nn : 0 ≤ Y ω := by
      by_cases h : ω ∈ {ω | B 0 ω ≤ M}
      · simp only [Y, Set.indicator_of_mem h]; exact hB0
      · simp only [Y, Set.indicator_of_notMem h]; exact le_rfl
    have hY_le_B : Y ω ≤ B 0 ω := by
      by_cases h : ω ∈ {ω | B 0 ω ≤ M}
      · simp only [Y, Set.indicator_of_mem h]; exact le_rfl
      · simp only [Y, Set.indicator_of_notMem h]; exact hB0
    have hY_le_M : Y ω ≤ M := by
      by_cases h : ω ∈ {ω | B 0 ω ≤ M}
      · simp only [Y, Set.indicator_of_mem h]; exact h
      · simp only [Y, Set.indicator_of_notMem h]; exact hM
    have h1 := exp_sub_one_sub_le_rpow_mul_exp (mul_nonneg hθ hY_nn) hb1 hb2
    have h2 : (θ * Y ω) ^ b = θ ^ b * (Y ω) ^ b := Real.mul_rpow hθ hY_nn
    have h3 : (Y ω) ^ b ≤ (B 0 ω) ^ b := Real.rpow_le_rpow hY_nn hY_le_B (by linarith)
    have h4 : Real.exp (θ * Y ω) ≤ Real.exp (θ * M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hY_le_M hθ)
    have h5 : θ ^ b * (Y ω) ^ b * Real.exp (θ * Y ω) ≤
        θ ^ b * Real.exp (θ * M) * (B 0 ω) ^ b := by
      have ha : 0 ≤ θ ^ b := Real.rpow_nonneg hθ b
      have hb_nn : 0 ≤ (Y ω) ^ b := Real.rpow_nonneg hY_nn b
      have hc_nn : 0 ≤ Real.exp (θ * Y ω) := (Real.exp_pos _).le
      calc
        θ ^ b * (Y ω) ^ b * Real.exp (θ * Y ω)
            ≤ θ ^ b * (B 0 ω) ^ b * Real.exp (θ * M) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3 ha) h4 hc_nn
                (mul_nonneg ha (Real.rpow_nonneg hB0 b))
        _ = θ ^ b * Real.exp (θ * M) * (B 0 ω) ^ b := by ring
    have h6 : θ * Y ω ≤ θ * B 0 ω := mul_le_mul_of_nonneg_left hY_le_B hθ
    rw [h2] at h1
    simp only [rhs]
    linarith
  have hint_le : ∫ ω, Real.exp (θ * Y ω) ∂μ ≤
      1 + θ * ρ + θ ^ b * Real.exp (θ * M) * ∫ ω, (B 0 ω) ^ b ∂μ := by
    have h1 := integral_mono_ae hY_int hrhs_int hpt
    have h2 : ∫ ω, rhs ω ∂μ = 1 + θ * ρ + θ ^ b * Real.exp (θ * M) * ∫ ω, (B 0 ω) ^ b ∂μ := by
      have ha : ∫ ω, (1 + θ * B 0 ω) ∂μ = 1 + θ * ρ := by
        rw [integral_add (integrable_const (1 : ℝ)) (hQ.integrableB.const_mul θ),
          integral_const, probReal_univ, one_smul, integral_const_mul, hQ.meanB]
      have hb : ∫ ω, rhs ω ∂μ =
          (∫ ω, (1 + θ * B 0 ω) ∂μ) + ∫ ω, (θ ^ b * Real.exp (θ * M) * (B 0 ω) ^ b) ∂μ :=
        integral_add ((integrable_const (1 : ℝ)).add (hQ.integrableB.const_mul θ))
          (hBb.const_mul (θ ^ b * Real.exp (θ * M)))
      rw [hb, ha, integral_const_mul]
    linarith
  have hexp := Real.add_one_le_exp (θ * ρ + θ ^ b * Real.exp (θ * M) * ∫ ω, (B 0 ω) ^ b ∂μ)
  linarith

/-- Negative exponential gap MGF bound (`foundations.tex` Lemma 1):
    using `E[A 0] = 1` and `A 0 ≥ 0`, for any `e > 0` there is `λ > 0` with
    `E[exp(-λ A 0)] ≤ exp(-λ + e λ / 2)`. -/
theorem exists_gap_neg_mgf {A B : ℤ → Ω → ℝ} {ρ e : ℝ} (he : 0 < e)
    (hQ : QueueInput μ A B ρ) :
    ∃ lam > 0, ∫ ω, Real.exp (-lam * A 0 ω) ∂μ ≤ Real.exp (-lam + e * lam / 2) := by
  let g : ℕ → Ω → ℝ := fun n ω =>
    let lam : ℝ := 1 / ((n : ℝ) + 1)
    (Real.exp (-(lam * A 0 ω)) - 1 + lam * A 0 ω) / lam
  have hlam_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) μ := fun n => by
    have hm : Measurable (A 0) := hQ.measurableA 0
    exact (((((measurable_const.mul hm).neg.exp).sub measurable_const).add
      (measurable_const.mul hm)).div_const _).aestronglyMeasurable
  have hg_bound : ∀ n, ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ A 0 ω := by
    intro n
    filter_upwards [hQ.nonnegativeA 0] with ω hA0
    have hl := hlam_pos n
    have hb := exp_neg_sub_one_add_bounds (mul_nonneg hl.le hA0)
    have hnn : 0 ≤ g n ω := div_nonneg hb.1 hl.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [g]
    exact (div_le_iff₀ hl).mpr (by linarith [hb.2.1])
  have hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 0) := by
    filter_upwards [hQ.nonnegativeA 0] with ω hA0
    have hhi : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (A 0 ω ^ (2 : ℕ) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.mul_const (A 0 ω ^ (2 : ℕ) / 2)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hhi
    · exact div_nonneg (exp_neg_sub_one_add_bounds (mul_nonneg (hlam_pos n).le hA0)).1 (hlam_pos n).le
    · have hl := hlam_pos n
      have hb := (exp_neg_sub_one_add_bounds (mul_nonneg hl.le hA0)).2.2
      simp only [g]
      rw [div_le_iff₀ hl]
      have : (1 / ((n : ℝ) + 1) * A 0 ω) ^ (2 : ℕ) / 2 =
          (1 / ((n : ℝ) + 1)) * (A 0 ω ^ (2 : ℕ) / 2) * (1 / ((n : ℝ) + 1)) := by ring
      linarith
  have hlim_int : Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (A 0) hg_meas hQ.integrableA hg_bound hg_lim
  obtain ⟨N, hN⟩ := (hlim_int.eventually (Iio_mem_nhds (by linarith : 0 < e / 2))).exists
  let lam : ℝ := 1 / ((N : ℝ) + 1)
  have hlam : 0 < lam := hlam_pos N
  refine ⟨lam, hlam, ?_⟩
  have hexp_int : Integrable (fun ω => Real.exp (-lam * A 0 ω)) μ := by
    refine Integrable.of_bound ((measurable_const.mul (hQ.measurableA 0)).exp).aestronglyMeasurable 1 ?_
    filter_upwards [hQ.nonnegativeA 0] with ω hA0
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have h_id : ∫ ω, g N ω ∂μ = (∫ ω, Real.exp (-lam * A 0 ω) ∂μ - 1 + lam) / lam := by
    have hgn : g N = fun ω => ((Real.exp (-lam * A 0 ω) - 1) + lam * A 0 ω) / lam := by
      ext ω; simp only [g, lam, neg_mul]
    rw [hgn, integral_div]
    congr 1
    have h1 : ∫ ω, ((Real.exp (-lam * A 0 ω) - 1) + lam * A 0 ω) ∂μ =
        (∫ ω, (Real.exp (-lam * A 0 ω) - 1) ∂μ) + ∫ ω, (lam * A 0 ω) ∂μ :=
      integral_add (hexp_int.sub (integrable_const (1 : ℝ))) (hQ.integrableA.const_mul lam)
    have h2 : ∫ ω, (Real.exp (-lam * A 0 ω) - 1) ∂μ =
        (∫ ω, Real.exp (-lam * A 0 ω) ∂μ) - 1 := by
      rw [integral_sub hexp_int (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
    rw [h1, h2, integral_const_mul, hQ.meanA, mul_one]
  rw [h_id, div_lt_iff₀ hlam] at hN
  have hle : ∫ ω, Real.exp (-lam * A 0 ω) ∂μ ≤ 1 + (-lam + e * lam / 2) := by linarith
  exact hle.trans (by linarith [Real.add_one_le_exp (-lam + e * lam / 2)])

end MomentAndMGF

section IntervalChernoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Chernoff bound for any finite interval of truncated services (`foundations.tex` Lemma 1). -/
theorem chernoff_interval_services {A B : ℤ → Ω → ℝ} {ρ b θ M t : ℝ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hθ : 0 < θ) (hM : 0 ≤ M)
    (hQ : QueueInput μ A B ρ)
    (hBb : Integrable (fun ω => (B 0 ω) ^ b) μ)
    (S : Finset ℤ) (cut : ℤ → ℝ) (hcut_nn : ∀ a ∈ S, 0 ≤ cut a) (hcut_le : ∀ a ∈ S, cut a ≤ M) :
    let Y : ℤ → Ω → ℝ := fun a => Set.indicator {ω | B a ω ≤ cut a} (B a)
    μ {ω | t < ∑ a ∈ S, Y a ω} ≤
      ENNReal.ofReal (Real.exp (-θ * t +
        (S.card : ℝ) * (θ * ρ + θ ^ b * Real.exp (θ * M) * ∫ ω, (B 0 ω) ^ b ∂μ))) := by
  intro Y
  let Z : ℤ → Ω → ℝ≥0∞ := fun a ω => ENNReal.ofReal (Real.exp (θ * Y a ω))
  have hmY : ∀ a : ℤ, Measurable (Y a) := fun a =>
    (hQ.measurableB a).indicator (measurableSet_le (hQ.measurableB a) measurable_const)
  have hmZ : ∀ a : ℤ, Measurable (Z a) := fun a =>
    ((measurable_const.mul (hmY a)).exp).ennreal_ofReal
  have hindB : iIndepFun B μ := by
    simpa [Function.comp] using hQ.independent.precomp (g := Sum.inr) (fun _ _ h => Sum.inr.inj h)
  have hindZ : iIndepFun Z μ :=
    hindB.comp (fun a x => ENNReal.ofReal (Real.exp (θ * Set.indicator (Set.Iic (cut a)) id x)))
      (fun a => ((measurable_const.mul (measurable_id.indicator measurableSet_Iic)).exp).ennreal_ofReal)
  have hprod_eq : ∀ ω, ∏ a ∈ S, Z a ω = ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S, Y a ω)) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum]
    have : ∀ s : Finset ℤ, ∏ a ∈ s, ENNReal.ofReal (Real.exp (θ * Y a ω)) =
        ENNReal.ofReal (∏ a ∈ s, Real.exp (θ * Y a ω)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact this S
  have hmarkov : ENNReal.ofReal (Real.exp (θ * t)) * μ {ω | t < ∑ a ∈ S, Y a ω} ≤
      ∫⁻ ω, ∏ a ∈ S, Z a ω ∂μ := by
    have hsub : {ω | t < ∑ a ∈ S, Y a ω} ⊆
        {ω | ENNReal.ofReal (Real.exp (θ * t)) ≤ ∏ a ∈ S, Z a ω} := by
      intro ω hω
      change t < ∑ a ∈ S, Y a ω at hω
      show ENNReal.ofReal (Real.exp (θ * t)) ≤ ∏ a ∈ S, Z a ω
      rw [hprod_eq ω]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hθ.le))
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral (Finset.measurable_prod S (fun a _ => hmZ a)) _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S Z hindZ hmZ] at hmarkov
  -- Bound each factor ∫⁻ ω, Z a ω by identical distribution + mgf_truncated_service
  set K := θ * ρ + θ ^ b * Real.exp (θ * M) * ∫ ω, (B 0 ω) ^ b ∂μ
  have hfac : ∀ a ∈ S, ∫⁻ ω, Z a ω ∂μ ≤ ENNReal.ofReal (Real.exp K) := by
    intro a ha
    have hcut_a : 0 ≤ cut a := hcut_nn a ha
    have hcut_M : cut a ≤ M := hcut_le a ha
    have h_ident : IdentDistrib (B a) (B 0) μ μ :=
      ⟨(hQ.measurableB a).aemeasurable, (hQ.measurableB 0).aemeasurable, hQ.sameB a⟩
    let φ : ℝ → ℝ := fun x => Real.exp (θ * Set.indicator (Set.Iic (cut a)) id x)
    have hφ_meas : Measurable φ := (measurable_const.mul (measurable_id.indicator measurableSet_Iic)).exp
    have hZ_eq : Z a = fun ω => ENNReal.ofReal (φ (B a ω)) := rfl
    have hZ_lint : ∫⁻ ω, Z a ω ∂μ = ∫⁻ ω, ENNReal.ofReal (φ (B 0 ω)) ∂μ := by
      have h1 := ((h_ident.comp hφ_meas).comp ENNReal.measurable_ofReal).lintegral_eq
      have hYeq : ∀ ω, φ (B a ω) = Real.exp (θ * Y a ω) := fun ω => by
        by_cases h : B a ω ≤ cut a
        · simp [φ, Y, h]
        · simp [φ, Y, h]
      simp only [Function.comp_def, hYeq] at h1
      exact h1
    rw [hZ_lint]
    have hle_M : ∀ ω, φ (B 0 ω) ≤ Real.exp (θ * Set.indicator {ω | B 0 ω ≤ M} (B 0) ω) := by
      intro ω
      by_cases h1 : B 0 ω ≤ cut a
      · have h2 : ω ∈ {ω | B 0 ω ≤ M} := h1.trans hcut_M
        simp only [φ, Set.indicator_of_mem (show B 0 ω ∈ Set.Iic (cut a) from h1),
          Set.indicator_of_mem h2, id_eq, le_refl]
      · by_cases h2 : ω ∈ {ω | B 0 ω ≤ M}
        · simp only [φ, Set.indicator_of_notMem (show B 0 ω ∉ Set.Iic (cut a) from h1),
            Set.indicator_of_mem h2, mul_zero]
          apply Real.exp_le_exp.mpr
          have hB0 : 0 ≤ B 0 ω := le_trans hcut_a (le_of_not_ge h1)
          exact mul_nonneg hθ.le hB0
        · simp only [φ, Set.indicator_of_notMem (show B 0 ω ∉ Set.Iic (cut a) from h1),
            Set.indicator_of_notMem h2, le_refl]
    have hstep1 : ∫⁻ ω, ENNReal.ofReal (φ (B 0 ω)) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Set.indicator {ω | B 0 ω ≤ M} (B 0) ω)) ∂μ :=
      lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hle_M ω))
    have hYM_int : Integrable (fun ω => Real.exp (θ * Set.indicator {ω | B 0 ω ≤ M} (B 0) ω)) μ := by
      refine Integrable.of_bound
        ((measurable_const.mul ((hQ.measurableB 0).indicator
          (measurableSet_le (hQ.measurableB 0) measurable_const))).exp).aestronglyMeasurable
        (Real.exp (θ * M)) ?_
      filter_upwards [hQ.nonnegativeB 0] with ω hB0
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      by_cases h : ω ∈ {ω | B 0 ω ≤ M}
      · rw [Set.indicator_of_mem h]; exact mul_le_mul_of_nonneg_left h hθ.le
      · rw [Set.indicator_of_notMem h, mul_zero]; exact mul_nonneg hθ.le hM
    have hstep2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Set.indicator {ω | B 0 ω ≤ M} (B 0) ω)) ∂μ =
        ENNReal.ofReal (∫ ω, Real.exp (θ * Set.indicator {ω | B 0 ω ≤ M} (B 0) ω) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hYM_int (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    exact (hstep1.trans_eq hstep2).trans
      (ENNReal.ofReal_le_ofReal (mgf_truncated_service hb1 hb2 hθ.le hM hQ hBb))
  have hprod_le : ∏ a ∈ S, ∫⁻ ω, Z a ω ∂μ ≤ ENNReal.ofReal (Real.exp ((S.card : ℝ) * K)) := by
    have h1 : ∏ a ∈ S, ∫⁻ ω, Z a ω ∂μ ≤ ∏ _a ∈ S, ENNReal.ofReal (Real.exp K) :=
      Finset.prod_le_prod' hfac
    rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos K).le, ← Real.exp_nat_mul] at h1
    exact h1
  have hcombined : ENNReal.ofReal (Real.exp (θ * t)) * μ {ω | t < ∑ a ∈ S, Y a ω} ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * K)) :=
    hmarkov.trans hprod_le
  have hpos : ENNReal.ofReal (Real.exp (θ * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have htop : ENNReal.ofReal (Real.exp (θ * t)) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    μ {ω | t < ∑ a ∈ S, Y a ω}
        = (ENNReal.ofReal (Real.exp (θ * t)))⁻¹ *
            (ENNReal.ofReal (Real.exp (θ * t)) * μ {ω | t < ∑ a ∈ S, Y a ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (θ * t)))⁻¹ * ENNReal.ofReal (Real.exp ((S.card : ℝ) * K)) :=
          mul_le_mul_right hcombined _
    _ = ENNReal.ofReal (Real.exp (-θ * t + (S.card : ℝ) * K)) := by
          rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
            ← Real.exp_neg, ← Real.exp_add]
          congr 2; ring

/-- Chernoff bound for any finite interval of interarrival gaps (`foundations.tex` Lemma 1). -/
theorem chernoff_interval_gaps {A B : ℤ → Ω → ℝ} {ρ lam e t : ℝ}
    (hlam : 0 < lam)
    (hQ : QueueInput μ A B ρ)
    (hmgf : ∫ ω, Real.exp (-lam * A 0 ω) ∂μ ≤ Real.exp (-lam + e * lam / 2))
    (S : Finset ℤ) :
    μ {ω | ∑ a ∈ S, A a ω < t} ≤
      ENNReal.ofReal (Real.exp (lam * t + (S.card : ℝ) * (-lam + e * lam / 2))) := by
  let Z : ℤ → Ω → ℝ≥0∞ := fun a ω => ENNReal.ofReal (Real.exp (-lam * A a ω))
  have hmZ : ∀ a : ℤ, Measurable (Z a) := fun a =>
    ((measurable_const.mul (hQ.measurableA a)).exp).ennreal_ofReal
  have hindA : iIndepFun A μ := by
    simpa [Function.comp] using hQ.independent.precomp (g := Sum.inl) (fun _ _ h => Sum.inl.inj h)
  have hindZ : iIndepFun Z μ :=
    hindA.comp (fun _ x => ENNReal.ofReal (Real.exp (-lam * x)))
      (fun _ => ((measurable_const.mul measurable_id).exp).ennreal_ofReal)
  have hprod_eq : ∀ ω, ∏ a ∈ S, Z a ω = ENNReal.ofReal (Real.exp (-lam * ∑ a ∈ S, A a ω)) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum]
    have : ∀ s : Finset ℤ, ∏ a ∈ s, ENNReal.ofReal (Real.exp (-lam * A a ω)) =
        ENNReal.ofReal (∏ a ∈ s, Real.exp (-lam * A a ω)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact this S
  have hmarkov : ENNReal.ofReal (Real.exp (-lam * t)) * μ {ω | ∑ a ∈ S, A a ω < t} ≤
      ∫⁻ ω, ∏ a ∈ S, Z a ω ∂μ := by
    have hsub : {ω | ∑ a ∈ S, A a ω < t} ⊆
        {ω | ENNReal.ofReal (Real.exp (-lam * t)) ≤ ∏ a ∈ S, Z a ω} := by
      intro ω hω
      change ∑ a ∈ S, A a ω < t at hω
      show ENNReal.ofReal (Real.exp (-lam * t)) ≤ ∏ a ∈ S, Z a ω
      rw [hprod_eq ω]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral (Finset.measurable_prod S (fun a _ => hmZ a)) _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S Z hindZ hmZ] at hmarkov
  have hfac : ∀ a ∈ S, ∫⁻ ω, Z a ω ∂μ ≤ ENNReal.ofReal (Real.exp (-lam + e * lam / 2)) := by
    intro a _
    have h_ident : IdentDistrib (A a) (A 0) μ μ :=
      ⟨(hQ.measurableA a).aemeasurable, (hQ.measurableA 0).aemeasurable, hQ.sameA a⟩
    let φ : ℝ → ℝ := fun x => Real.exp (-lam * x)
    have hφ_meas : Measurable φ := (measurable_const.mul measurable_id).exp
    have hZ_lint : ∫⁻ ω, Z a ω ∂μ = ∫⁻ ω, ENNReal.ofReal (φ (A 0 ω)) ∂μ := by
      have h1 := ((h_ident.comp hφ_meas).comp ENNReal.measurable_ofReal).lintegral_eq
      simpa [Z, φ, Function.comp_def] using h1
    rw [hZ_lint]
    have hA_int : Integrable (fun ω => Real.exp (-lam * A 0 ω)) μ := by
      refine Integrable.of_bound ((measurable_const.mul (hQ.measurableA 0)).exp).aestronglyMeasurable 1 ?_
      filter_upwards [hQ.nonnegativeA 0] with ω hA0
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hA_int (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hmgf
  have hprod_le : ∏ a ∈ S, ∫⁻ ω, Z a ω ∂μ ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * (-lam + e * lam / 2))) := by
    have h1 : ∏ a ∈ S, ∫⁻ ω, Z a ω ∂μ ≤ ∏ _a ∈ S, ENNReal.ofReal (Real.exp (-lam + e * lam / 2)) :=
      Finset.prod_le_prod' hfac
    rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul] at h1
    exact h1
  have hcombined := hmarkov.trans hprod_le
  have hpos : ENNReal.ofReal (Real.exp (-lam * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have htop : ENNReal.ofReal (Real.exp (-lam * t)) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    μ {ω | ∑ a ∈ S, A a ω < t}
        = (ENNReal.ofReal (Real.exp (-lam * t)))⁻¹ *
            (ENNReal.ofReal (Real.exp (-lam * t)) * μ {ω | ∑ a ∈ S, A a ω < t}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (-lam * t)))⁻¹ *
          ENNReal.ofReal (Real.exp ((S.card : ℝ) * (-lam + e * lam / 2))) :=
          mul_le_mul_right hcombined _
    _ = ENNReal.ofReal (Real.exp (lam * t + (S.card : ℝ) * (-lam + e * lam / 2))) := by
          rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
            ← Real.exp_neg, ← Real.exp_add]
          congr 2; ring

end IntervalChernoff

section SimultaneousEnvelope

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma tsum_telescope_bound (f : ℕ → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, f n ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)))) :
    ∑' n : ℕ, f n ≤ ENNReal.ofReal C := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hstep1 : ∑ n ∈ s, f n ≤ ∑ n ∈ Finset.range N, f n :=
    Finset.sum_le_sum_of_subset hsub
  have hstep2 : ∑ n ∈ Finset.range N, f n ≤
      ∑ n ∈ Finset.range N, ENNReal.ofReal (C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) :=
    Finset.sum_le_sum fun n _ => hf n
  have hnn : ∀ n : ℕ, 0 ≤ C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := fun n => by
    apply mul_nonneg hC
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hstep3 : ∑ n ∈ Finset.range N, ENNReal.ofReal (C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) =
      ENNReal.ofReal (∑ n ∈ Finset.range N, C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) :=
    (ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)).symm
  have htele : ∀ M : ℕ, ∑ n ∈ Finset.range M, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
      1 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_le : ∑ n ∈ Finset.range N, C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) ≤ C := by
    rw [← Finset.mul_sum, htele N]
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    nlinarith
  exact (hstep1.trans hstep2).trans (hstep3.trans_le (ENNReal.ofReal_le_ofReal hsum_le))

private lemma rpow_neg_three_le_telescope {x Q : ℝ} (hx : 1 ≤ x) (hQ : 0 < Q) (n : ℕ) :
    (x + ((n + 1 : ℕ) : ℝ)) ^ (-(Q + 3)) ≤
      x ^ (-Q) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
  set u : ℝ := x + ((n + 1 : ℕ) : ℝ)
  have hu_ge_x : x ≤ u := by simp only [u]; linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu_ge_x
  have hu_ge_one : 1 ≤ u := le_trans hx hu_ge_x
  have hsplit : u ^ (-(Q + 3)) = u ^ (-Q) * u ^ (-1 : ℝ) * u ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
    congr 1; ring
  have h1 : u ^ (-Q) ≤ x ^ (-Q) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hu_ge_x (by linarith)
  have h2 : u ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu_ge_one (by norm_num)
  have h3 : u ^ (-2 : ℝ) ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    have hsub : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp; ring
    rw [hsub]
    have hpow2 : u ^ (-2 : ℝ) = 1 / u ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        Real.rpow_natCast, one_div]
    rw [hpow2]
    apply one_div_le_one_div_of_le (by positivity)
    have ha : (n : ℝ) + 1 ≤ u := by simp only [u]; push_cast; linarith
    have hb : (n : ℝ) + 2 ≤ u := by simp only [u]; push_cast; linarith
    nlinarith
  rw [hsplit]
  have h12 : u ^ (-Q) * u ^ (-1 : ℝ) ≤ x ^ (-Q) := by
    calc
      u ^ (-Q) * u ^ (-1 : ℝ) ≤ x ^ (-Q) * 1 :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg (by linarith) _)
      _ = x ^ (-Q) := mul_one _
  exact mul_le_mul h12 h3 (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg (by linarith) _)

/-- The simultaneous good event for truncated services and gaps on all past intervals `0 ≤ a < i`. -/
def EnvelopeGoodEvent (A B : ℤ → Ω → ℝ) (ρ δ e x : ℝ) : Set Ω :=
  {ω |
    (∀ i a : ℕ, a < i →
      ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
        Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω ≤
          ρ * ((i : ℝ) - a) + e * (x + i)) ∧
    (∀ i a : ℕ, a < i →
      ((i : ℝ) - a) - e * (x + i) ≤
        ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A z ω)}

private lemma log_rpow_decay {A₀ b Mb : ℝ} (hA₀ : 0 < A₀) (hb1 : 1 < b) (hMb_nn : 0 ≤ Mb) :
    Tendsto (fun u : ℝ => (A₀ * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  have hε : 0 < (b - 1) / (4 * b) := by positivity
  set ε : ℝ := (b - 1) / (4 * b)
  have hdom : Tendsto (fun u : ℝ => (A₀ / ε) ^ b * Mb * u ^ (-(b - 1) / 4)) atTop (𝓝 0) := by
    have hneg : -(b - 1) / 4 = -((b - 1) / 4) := by ring
    have h1 : Tendsto (fun u : ℝ => u ^ (-(b - 1) / 4)) atTop (𝓝 0) := by
      rw [hneg]
      exact tendsto_rpow_neg_atTop (by linarith)
    have h2 := h1.const_mul ((A₀ / ε) ^ b * Mb)
    rwa [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hA₀.le hlog_nn) b)
      (Real.rpow_nonneg (by linarith) _)) hMb_nn
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := by linarith
    have hlog_le : Real.log u ≤ u ^ ε / ε := by
      have h1 : Real.log (u ^ ε) ≤ u ^ ε := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 ε)]
      rw [Real.log_rpow hu0] at h1
      exact (le_div_iff₀' hε).mpr h1
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
    have hmul_le : A₀ * Real.log u ≤ (A₀ / ε) * u ^ ε := by
      calc
        A₀ * Real.log u ≤ A₀ * (u ^ ε / ε) := mul_le_mul_of_nonneg_left hlog_le hA₀.le
        _ = (A₀ / ε) * u ^ ε := by ring
    have hpow_le : (A₀ * Real.log u) ^ b ≤ (A₀ / ε) ^ b * u ^ ((b - 1) / 4) := by
      have hεb : ε * b = (b - 1) / 4 := by dsimp [ε]; field_simp [hb0.ne']
      calc
        (A₀ * Real.log u) ^ b ≤ ((A₀ / ε) * u ^ ε) ^ b :=
          Real.rpow_le_rpow (mul_nonneg hA₀.le hlog_nn) hmul_le hb0.le
        _ = (A₀ / ε) ^ b * (u ^ ε) ^ b :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hu0.le ε)
        _ = (A₀ / ε) ^ b * u ^ (ε * b) := by rw [← Real.rpow_mul hu0.le]
        _ = (A₀ / ε) ^ b * u ^ ((b - 1) / 4) := by rw [hεb]
    have hexp_comb : u ^ ((b - 1) / 4) * u ^ (-(b - 1) / 2) = u ^ (-(b - 1) / 4) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    calc
      (A₀ * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb
          ≤ ((A₀ / ε) ^ b * u ^ ((b - 1) / 4)) * u ^ (-(b - 1) / 2) * Mb :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hu0.le _)) hMb_nn
      _ = (A₀ / ε) ^ b * Mb * (u ^ ((b - 1) / 4) * u ^ (-(b - 1) / 2)) := by ring
      _ = (A₀ / ε) ^ b * Mb * u ^ (-(b - 1) / 4) := by rw [hexp_comb]

/-- Simultaneous high-probability bound for `EnvelopeGoodEvent` (`foundations.tex` Lemma 1):
    for any `e > 0` and `Q > 0`, there exist `δ_max > 0` and `C > 0` such that for every
    `0 < δ ≤ δ_max` and all sufficiently large `x`,
    `μ (EnvelopeGoodEvent A B ρ δ e x)ᶜ ≤ ENNReal.ofReal (C * x ^ (-Q))`. -/
theorem envelope_good_event_prob {A B : ℤ → Ω → ℝ} {ρ α e Q : ℝ}
    (hα : 1 < α) (he : 0 < e) (hQ_pos : 0 < Q)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∃ δ_max > 0, ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      ∀ᶠ x in atTop, μ (EnvelopeGoodEvent A B ρ δ e x)ᶜ ≤ ENNReal.ofReal (C * x ^ (-Q)) := by
  set b : ℝ := (1 + min α 2) / 2
  have hb1 : 1 < b := by
    have : 1 < min α 2 := lt_min hα (by norm_num)
    dsimp only [b]; linarith
  have hbα : b < α := by
    have : min α 2 ≤ α := min_le_left α 2
    have : 1 < min α 2 := lt_min hα (by norm_num)
    dsimp only [b]; linarith
  have hb2 : b ≤ 2 := by
    have : min α 2 ≤ 2 := min_le_right α 2
    dsimp only [b]; linarith
  have hBb : Integrable (fun ω => (B 0 ω) ^ b) μ := integrable_rpow_service hb1 hbα hQ hF
  set Mb : ℝ := ∫ ω, (B 0 ω) ^ b ∂μ
  have hMb_nn : 0 ≤ Mb := integral_nonneg_of_ae ((hQ.nonnegativeB 0).mono fun _ h => Real.rpow_nonneg h b)
  set A₀ : ℝ := (Q + 4) / e
  have hA₀ : 0 < A₀ := by positivity
  set δ_max : ℝ := (b - 1) / (2 * A₀)
  have hδ_max : 0 < δ_max := by
    have hb_sub : 0 < b - 1 := by linarith
    positivity
  obtain ⟨lam, hlam, hmgf⟩ := exists_gap_neg_mgf he hQ
  set c₀ : ℝ := e * lam / 2
  have hc₀ : 0 < c₀ := by positivity
  set k_exp : ℕ := Nat.ceil (Q + 4)
  have hk_exp : Q + 4 ≤ (k_exp : ℝ) := Nat.le_ceil (Q + 4)
  set C_gap : ℝ := (Nat.factorial k_exp : ℝ) / c₀ ^ k_exp
  have hC_gap : 0 < C_gap := by positivity
  refine ⟨δ_max, hδ_max, Real.exp 1 + C_gap, by positivity, fun δ hδ_pos hδ_le => ?_⟩
  have hlog_small := log_rpow_decay hA₀ hb1 hMb_nn
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hlog_small.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop (max 2 x₁)] with x hx
  have hx2 : 2 ≤ x := (le_max_left 2 x₁).trans hx
  have hxx₁ : x₁ ≤ x := (le_max_right 2 x₁).trans hx
  -- Split complement into service-bad union and gap-bad union
  let badServ : ℕ → ℕ → Set Ω := fun i a =>
    {ω | ρ * ((i : ℝ) - a) + e * (x + i) <
      ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
        Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω}
  let badGap : ℕ → ℕ → Set Ω := fun i a =>
    {ω | ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A z ω <
      ((i : ℝ) - a) - e * (x + i)}
  have hsub_compl : (EnvelopeGoodEvent A B ρ δ e x)ᶜ ⊆
      (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badServ (n + 1) a) ∪
      (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badGap (n + 1) a) := by
    intro ω hω
    simp only [Set.mem_compl_iff, EnvelopeGoodEvent, Set.mem_setOf_eq, not_and_or, not_forall] at hω
    rcases hω with ⟨i, a, hai, hbad⟩ | ⟨i, a, hai, hbad⟩
    · left
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion (Finset.mem_range.mpr hai) (lt_of_not_ge hbad)⟩
    · right
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion (Finset.mem_range.mpr hai) (lt_of_not_ge hbad)⟩
  -- Bound the service-bad union
  have hserv_bound : μ (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badServ (n + 1) a) ≤
      ENNReal.ofReal (Real.exp 1 * x ^ (-Q)) := by
    refine (measure_iUnion_le _).trans ?_
    refine tsum_telescope_bound _ (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg (by linarith) _)) ?_
    intro n
    set i : ℕ := n + 1
    set u : ℝ := x + (i : ℝ)
    have hu2 : 2 ≤ u := by simp only [u]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hu_pos : 0 < u := by linarith
    have hu_x1 : x₁ ≤ u := by simp only [u]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
    let θ : ℝ := A₀ * Real.log u / u
    have hθ_pos : 0 < θ := by positivity
    let M : ℝ := δ * u
    have hM_nn : 0 ≤ M := by positivity
    have hper_a : ∀ a ∈ Finset.range i, μ (badServ i a) ≤ ENNReal.ofReal (Real.exp 1 * u ^ (-(Q + 4))) := by
      intro a ha
      have hai : a < i := Finset.mem_range.mp ha
      let S := Finset.Ico (-(i : ℤ)) (-(a : ℤ))
      have hcard : (S.card : ℝ) = (i : ℝ) - a := by
        have hc : S.card = i - a := by simp only [S, Int.card_Ico]; omega
        rw [hc, Nat.cast_sub hai.le]
      have hcut_nn : ∀ z ∈ S, 0 ≤ δ * (x + ((-z : ℤ) : ℝ)) := by
        intro z hz
        simp only [S, Finset.mem_Ico] at hz
        have hneg : (0 : ℝ) ≤ ((-z : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ -z := by omega
          exact_mod_cast this
        exact mul_nonneg hδ_pos.le (by linarith)
      have hcut_le : ∀ z ∈ S, δ * (x + ((-z : ℤ) : ℝ)) ≤ M := by
        intro z hz
        simp only [S, Finset.mem_Ico] at hz
        have hneg : ((-z : ℤ) : ℝ) ≤ (i : ℝ) := by
          have : -z ≤ (i : ℤ) := by omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      have hch := chernoff_interval_services hb1.le hb2 hθ_pos hM_nn hQ hBb S
        (fun z => δ * (x + ((-z : ℤ) : ℝ))) hcut_nn hcut_le
        (t := ρ * ((i : ℝ) - a) + e * u)
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hcard]
      -- Simplify exponent: -θ*(ρ*(i-a) + e*u) + (i-a)*(θ*ρ + θ^b * exp(θ*M) * Mb)
      have hθeu : θ * (e * u) = (Q + 4) * Real.log u := by
        dsimp only [θ, A₀]
        field_simp [hu_pos.ne', he.ne']
      have hθM : θ * M ≤ ((b - 1) / 2) * Real.log u := by
        have h1 : θ * M = A₀ * δ * Real.log u := by
          dsimp only [θ, M]; field_simp [hu_pos.ne']
        rw [h1]
        have hAδ : A₀ * δ ≤ (b - 1) / 2 := by
          have := mul_le_mul_of_nonneg_left hδ_le hA₀.le
          have h2 : A₀ * δ_max = (b - 1) / 2 := by dsimp only [δ_max]; field_simp [hA₀.ne']
          linarith
        exact mul_le_mul_of_nonneg_right hAδ hlog_pos.le
      have hexp_M : Real.exp (θ * M) ≤ u ^ ((b - 1) / 2) := by
        calc
          Real.exp (θ * M) ≤ Real.exp (((b - 1) / 2) * Real.log u) := Real.exp_le_exp.mpr hθM
          _ = u ^ ((b - 1) / 2) := by rw [mul_comm, ← Real.rpow_def_of_pos hu_pos]
      have hℓ_le : (i : ℝ) - a ≤ u := by
        have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        simp only [u]; linarith
      have hℓ_nn : 0 ≤ (i : ℝ) - a := by
        have : (a : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hai.le
        linarith
      have hsecond : ((i : ℝ) - a) * (θ ^ b * Real.exp (θ * M) * Mb) ≤ 1 := by
        have hθb : θ ^ b = (A₀ * Real.log u) ^ b * u ^ (-b) := by
          dsimp only [θ]
          rw [Real.div_rpow (mul_nonneg hA₀.le hlog_pos.le) hu_pos.le,
            Real.rpow_neg hu_pos.le, div_eq_mul_inv]
        have hpow_comb : u * u ^ (-b) * u ^ ((b - 1) / 2) = u ^ (-(b - 1) / 2) := by
          have hu1 : u * u ^ (-b) = u ^ (1 + (-b)) := by
            rw [Real.rpow_add hu_pos, Real.rpow_one]
          rw [hu1, ← Real.rpow_add hu_pos]
          congr 1; ring
        have hstep : ((i : ℝ) - a) * (θ ^ b * Real.exp (θ * M) * Mb) ≤
            u * (((A₀ * Real.log u) ^ b * u ^ (-b)) * u ^ ((b - 1) / 2) * Mb) := by
          have ha1 : θ ^ b * Real.exp (θ * M) * Mb ≤
              ((A₀ * Real.log u) ^ b * u ^ (-b)) * u ^ ((b - 1) / 2) * Mb := by
            rw [hθb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_M (mul_nonneg (Real.rpow_nonneg (mul_nonneg hA₀.le hlog_pos.le) b)
                (Real.rpow_nonneg hu_pos.le _))) hMb_nn
          exact mul_le_mul hℓ_le ha1 (by positivity) hu_pos.le
        have hrearr : u * (((A₀ * Real.log u) ^ b * u ^ (-b)) * u ^ ((b - 1) / 2) * Mb) =
            (A₀ * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb := by
          calc
            u * (((A₀ * Real.log u) ^ b * u ^ (-b)) * u ^ ((b - 1) / 2) * Mb)
                = (A₀ * Real.log u) ^ b * (u * u ^ (-b) * u ^ ((b - 1) / 2)) * Mb := by ring
            _ = (A₀ * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb := by rw [hpow_comb]
        have hx1_u : (A₀ * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb ≤ 1 := hx₁ u hu_x1
        linarith
      have hexp_le : -θ * (ρ * ((i : ℝ) - a) + e * u) +
          ((i : ℝ) - a) * (θ * ρ + θ ^ b * Real.exp (θ * M) * Mb) ≤
          1 + (-(Q + 4)) * Real.log u := by
        linarith
      calc
        Real.exp (-θ * (ρ * ((i : ℝ) - a) + e * u) +
            ((i : ℝ) - a) * (θ * ρ + θ ^ b * Real.exp (θ * M) * Mb))
            ≤ Real.exp (1 + (-(Q + 4)) * Real.log u) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp 1 * Real.exp ((-(Q + 4)) * Real.log u) := Real.exp_add _ _
        _ = Real.exp 1 * u ^ (-(Q + 4)) := by
            rw [mul_comm (-(Q + 4)), ← Real.rpow_def_of_pos hu_pos]
    have hunion : μ (⋃ a ∈ Finset.range i, badServ i a) ≤
        ∑ a ∈ Finset.range i, μ (badServ i a) := measure_biUnion_finset_le _ _
    have hsum_le : ∑ a ∈ Finset.range i, μ (badServ i a) ≤
        ENNReal.ofReal ((i : ℝ) * (Real.exp 1 * u ^ (-(Q + 4)))) := by
      have h1 : ∑ a ∈ Finset.range i, μ (badServ i a) ≤
          ∑ _a ∈ Finset.range i, ENNReal.ofReal (Real.exp 1 * u ^ (-(Q + 4))) :=
        Finset.sum_le_sum hper_a
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg i)] at h1
      exact h1
    refine (hunion.trans hsum_le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hi_le_u : (i : ℝ) ≤ u := by simp only [u]; linarith
    have hu_pow : u * u ^ (-(Q + 4)) = u ^ (-(Q + 3)) := by
      have h1 : u ^ (1 + -(Q + 4)) = u * u ^ (-(Q + 4)) := by
        rw [Real.rpow_add hu_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    have htele := rpow_neg_three_le_telescope (by linarith : 1 ≤ x) hQ_pos n
    calc
      (i : ℝ) * (Real.exp 1 * u ^ (-(Q + 4)))
          ≤ u * (Real.exp 1 * u ^ (-(Q + 4))) :=
            mul_le_mul_of_nonneg_right hi_le_u (by positivity)
      _ = Real.exp 1 * (u * u ^ (-(Q + 4))) := by ring
      _ = Real.exp 1 * u ^ (-(Q + 3)) := by rw [hu_pow]
      _ ≤ Real.exp 1 * (x ^ (-Q) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left htele (Real.exp_pos 1).le
      _ = Real.exp 1 * x ^ (-Q) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by ring
  -- Bound the gap-bad union
  have hgap_bound : μ (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badGap (n + 1) a) ≤
      ENNReal.ofReal (C_gap * x ^ (-Q)) := by
    refine (measure_iUnion_le _).trans ?_
    refine tsum_telescope_bound _ (mul_nonneg hC_gap.le (Real.rpow_nonneg (by linarith) _)) ?_
    intro n
    set i : ℕ := n + 1
    set u : ℝ := x + (i : ℝ)
    have hu2 : 2 ≤ u := by simp only [u]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hu_pos : 0 < u := by linarith
    have hper_a : ∀ a ∈ Finset.range i, μ (badGap i a) ≤ ENNReal.ofReal (C_gap * u ^ (-(Q + 4))) := by
      intro a ha
      have hai : a < i := Finset.mem_range.mp ha
      let S := Finset.Ico (-(i : ℤ)) (-(a : ℤ))
      have hcard : (S.card : ℝ) = (i : ℝ) - a := by
        have hc : S.card = i - a := by simp only [S, Int.card_Ico]; omega
        rw [hc, Nat.cast_sub hai.le]
      have hch := chernoff_interval_gaps hlam hQ hmgf S (t := ((i : ℝ) - a) - e * u)
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hcard]
      have hℓ_le : (i : ℝ) - a ≤ u := by
        have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        simp only [u]; linarith
      have hexp_arg : lam * (((i : ℝ) - a) - e * u) + ((i : ℝ) - a) * (-lam + e * lam / 2) ≤ -(c₀ * u) := by
        have h1 : lam * (((i : ℝ) - a) - e * u) + ((i : ℝ) - a) * (-lam + e * lam / 2) =
            c₀ * ((i : ℝ) - a) - 2 * c₀ * u := by dsimp only [c₀]; ring
        rw [h1]
        nlinarith
      have hexp_inv : Real.exp (-(c₀ * u)) ≤ C_gap * u ^ (-(k_exp : ℝ)) := by
        have hfac := Real.pow_div_factorial_le_exp (c₀ * u) (by positivity) k_exp
        have hpos_cu : 0 < (c₀ * u) ^ k_exp := by positivity
        have hpos_fac : (0 : ℝ) < (Nat.factorial k_exp : ℝ) := by positivity
        rw [Real.exp_neg]
        have h1 : (Real.exp (c₀ * u))⁻¹ ≤ ((c₀ * u) ^ k_exp / (Nat.factorial k_exp : ℝ))⁻¹ :=
          inv_anti₀ (div_pos hpos_cu hpos_fac) hfac
        rw [inv_div, mul_pow, div_mul_eq_div_div, div_eq_mul_inv] at h1
        have hpow : (u ^ k_exp)⁻¹ = u ^ (-(k_exp : ℝ)) := by
          rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast]
        rw [hpow] at h1
        exact h1
      have hpow_le : u ^ (-(k_exp : ℝ)) ≤ u ^ (-(Q + 4)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u) (by linarith)
      calc
        Real.exp (lam * (((i : ℝ) - a) - e * u) + ((i : ℝ) - a) * (-lam + e * lam / 2))
            ≤ Real.exp (-(c₀ * u)) := Real.exp_le_exp.mpr hexp_arg
        _ ≤ C_gap * u ^ (-(k_exp : ℝ)) := hexp_inv
        _ ≤ C_gap * u ^ (-(Q + 4)) := mul_le_mul_of_nonneg_left hpow_le hC_gap.le
    have hunion : μ (⋃ a ∈ Finset.range i, badGap i a) ≤
        ∑ a ∈ Finset.range i, μ (badGap i a) := measure_biUnion_finset_le _ _
    have hsum_le : ∑ a ∈ Finset.range i, μ (badGap i a) ≤
        ENNReal.ofReal ((i : ℝ) * (C_gap * u ^ (-(Q + 4)))) := by
      have h1 : ∑ a ∈ Finset.range i, μ (badGap i a) ≤
          ∑ _a ∈ Finset.range i, ENNReal.ofReal (C_gap * u ^ (-(Q + 4))) :=
        Finset.sum_le_sum hper_a
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg i)] at h1
      exact h1
    refine (hunion.trans hsum_le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hi_le_u : (i : ℝ) ≤ u := by simp only [u]; linarith
    have hu_pow : u * u ^ (-(Q + 4)) = u ^ (-(Q + 3)) := by
      have h1 : u ^ (1 + -(Q + 4)) = u * u ^ (-(Q + 4)) := by
        rw [Real.rpow_add hu_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    have htele := rpow_neg_three_le_telescope (by linarith : 1 ≤ x) hQ_pos n
    calc
      (i : ℝ) * (C_gap * u ^ (-(Q + 4)))
          ≤ u * (C_gap * u ^ (-(Q + 4))) :=
            mul_le_mul_of_nonneg_right hi_le_u (by positivity)
      _ = C_gap * (u * u ^ (-(Q + 4))) := by ring
      _ = C_gap * u ^ (-(Q + 3)) := by rw [hu_pow]
      _ ≤ C_gap * (x ^ (-Q) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left htele hC_gap.le
      _ = C_gap * x ^ (-Q) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by ring
  calc
    μ (EnvelopeGoodEvent A B ρ δ e x)ᶜ
        ≤ μ ((⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badServ (n + 1) a) ∪
            (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badGap (n + 1) a)) := measure_mono hsub_compl
    _ ≤ μ (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badServ (n + 1) a) +
        μ (⋃ n : ℕ, ⋃ a ∈ Finset.range (n + 1), badGap (n + 1) a) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp 1 * x ^ (-Q)) + ENNReal.ofReal (C_gap * x ^ (-Q)) :=
          add_le_add hserv_bound hgap_bound
    _ = ENNReal.ofReal ((Real.exp 1 + C_gap) * x ^ (-Q)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- Tail sum bound `∑'_{l ≥ 1} F(δ * (x + l)) = O(H(x))` for regularly varying `F` with `α > 1`. -/
theorem riemann_tail_sum_O_H {F : ℝ → ℝ} {α δ : ℝ}
    (hα : 1 < α) (hδ : 0 < δ)
    (hanti : Antitone F) (hF_nn : ∀ t, 0 ≤ F t) (hF : RegularServiceTail α F) :
    ∃ C > 0, ∀ᶠ x in atTop,
      ∑' n : ℕ, ENNReal.ofReal (F (δ * (x + ((n + 1 : ℕ) : ℝ)))) ≤ ENNReal.ofReal (C * H F x) := by
  have hζ : 0 < (α - 1) / 2 := by linarith
  obtain ⟨x₀, hx₀, _, _, C₂, hC₂, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  have hF_scale : Tendsto (fun x => F (δ * x) / F x) atTop (𝓝 (δ ^ (-α))) :=
    regularServiceTail_ratio hF hδ
  have hδ_pow_pos : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ (-α)
  have hF_le_2 : ∀ᶠ x in atTop, F (δ * x) ≤ 2 * δ ^ (-α) * F x := by
    filter_upwards [hF_scale.eventually (Iio_mem_nhds (by linarith : δ ^ (-α) < 2 * δ ^ (-α))),
      regularServiceTail_pos hF] with x hx hFx
    exact (div_lt_iff₀ hFx).mp hx |>.le
  set γ : ℝ := α - (α - 1) / 2
  have hγ : 1 < γ := by dsimp [γ]; linarith
  have hγ_sub : 0 < γ - 1 := by linarith
  refine ⟨2 * δ ^ (-α) * C₂ * (1 / (γ - 1)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (x₀ / δ) 1), hF_le_2, regularServiceTail_pos hF] with x hx hFδ hFx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hδx : x₀ ≤ δ * x := (div_le_iff₀' hδ).mp ((le_max_left _ _).trans hx)
  have hFδ_pos : 0 ≤ F (δ * x) := hF_nn (δ * x)
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (F (δ * (x + ((n + 1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (2 * δ ^ (-α) * C₂ * F x *
          (x ^ γ * ((((x + n : ℝ) ^ (-(γ - 1))) - ((x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1)))) / (γ - 1)))) := by
    intro n
    apply ENNReal.ofReal_le_ofReal
    have hu : 1 ≤ (x + ((n + 1 : ℕ) : ℝ)) / x := by
      rw [one_le_div hx0]; linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hpot_n := (hpot (δ * x) hδx ((x + ((n + 1 : ℕ) : ℝ)) / x) hu).2
    have hmul_eq : (x + ((n + 1 : ℕ) : ℝ)) / x * (δ * x) = δ * (x + ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hx0.ne']
    rw [hmul_eq] at hpot_n
    have hF_n : F (δ * (x + ((n + 1 : ℕ) : ℝ))) ≤
        C₂ * ((x + ((n + 1 : ℕ) : ℝ)) / x) ^ (-γ) * F (δ * x) := by
      by_cases hpos : 0 < F (δ * x)
      · have h1 := (div_le_iff₀ hpos).mp hpot_n
        have hγ_eq : -α + (α - 1) / 2 = -γ := by dsimp [γ]; ring
        rwa [hγ_eq] at h1
      · have hzero : F (δ * x) = 0 := le_antisymm (not_lt.mp hpos) hFδ_pos
        have hle0 : F (δ * (x + ((n + 1 : ℕ) : ℝ))) ≤ 0 := by
          rw [← hzero]
          apply hanti
          have : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
          nlinarith
        have hge0 : 0 ≤ F (δ * (x + ((n + 1 : ℕ) : ℝ))) := hF_nn _
        rw [le_antisymm hle0 hge0, hzero, mul_zero]
    have hmvt : (x + ((n + 1 : ℕ) : ℝ)) ^ (-γ) ≤
        ((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1) := by
      let φ : ℝ → ℝ := fun t => -(t ^ (-(γ - 1))) / (γ - 1)
      have ha : (0 : ℝ) < x + n := by positivity
      have hderiv : ∀ t ∈ Set.Icc (x + n) (x + ((n + 1 : ℕ) : ℝ)),
          HasDerivAt φ (t ^ (-γ)) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        have h1 := Real.hasDerivAt_rpow_const (p := -(γ - 1)) (Or.inl ht0.ne')
        have h2 := h1.neg.div_const (γ - 1)
        have hγ1 : γ - 1 ≠ 0 := by linarith
        have hd : -(-(γ - 1) * t ^ (-(γ - 1) - 1)) / (γ - 1) = t ^ (-γ) := by
          have hexp : -(γ - 1) - 1 = -γ := by ring
          rw [hexp]
          field_simp [hγ1]
        rwa [hd] at h2
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ (fun t => t ^ (-γ))
        (by push_cast; linarith : x + n < x + ((n + 1 : ℕ) : ℝ))
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
      have hdenom : x + ((n + 1 : ℕ) : ℝ) - (x + n) = 1 := by push_cast; ring
      rw [hdenom, div_one] at hce
      have hφ_diff : φ (x + ((n + 1 : ℕ) : ℝ)) - φ (x + n) =
          ((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1) := by
        simp only [φ]; ring
      rw [hφ_diff] at hce
      rw [← hce]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) hc.2.le (by linarith)
    have hdiv_rpow : ((x + ((n + 1 : ℕ) : ℝ)) / x) ^ (-γ) =
        x ^ γ * (x + ((n + 1 : ℕ) : ℝ)) ^ (-γ) := by
      rw [Real.div_rpow (by positivity) hx0.le, Real.rpow_neg hx0.le, div_inv_eq_mul, mul_comm]
    rw [hdiv_rpow] at hF_n
    have hdiff_nn : 0 ≤ ((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1) :=
      div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith))) hγ_sub.le
    calc
      F (δ * (x + ((n + 1 : ℕ) : ℝ)))
          ≤ C₂ * (x ^ γ * (x + ((n + 1 : ℕ) : ℝ)) ^ (-γ)) * F (δ * x) := hF_n
      _ ≤ C₂ * (x ^ γ * (((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1))) *
            (2 * δ ^ (-α) * F x) := by
          apply mul_le_mul _ hFδ hFδ_pos (mul_nonneg hC₂.le (mul_nonneg (Real.rpow_nonneg hx0.le γ) hdiff_nn))
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg hx0.le γ)) hC₂.le
      _ = 2 * δ ^ (-α) * C₂ * F x *
            (x ^ γ * (((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1))) := by
          ring
  -- Telescope the tsum over n : ℕ
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have h1 : ∑ n ∈ s, ENNReal.ofReal (F (δ * (x + ((n + 1 : ℕ) : ℝ)))) ≤
      ∑ n ∈ Finset.range N, ENNReal.ofReal (2 * δ ^ (-α) * C₂ * F x *
        (x ^ γ * (((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1)))) :=
    (Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_le_sum fun n _ => hterm n)
  have hnn : ∀ n : ℕ, 0 ≤ 2 * δ ^ (-α) * C₂ * F x *
      (x ^ γ * (((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1))) := by
    intro n
    have hdiff : 0 ≤ (x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1)) := by
      rw [sub_nonneg]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hx0.le γ)
      (div_nonneg hdiff (by linarith)))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have htele : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      ((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) =
      x ^ (-(γ - 1)) - (x + M : ℝ) ^ (-(γ - 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_eq : ∑ n ∈ Finset.range N, (2 * δ ^ (-α) * C₂ * F x *
        (x ^ γ * (((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1)))) =
      2 * δ ^ (-α) * C₂ * F x * (x ^ γ / (γ - 1)) *
        (x ^ (-(γ - 1)) - (x + N : ℝ) ^ (-(γ - 1))) := by
    have hfact : ∀ n : ℕ, 2 * δ ^ (-α) * C₂ * F x *
        (x ^ γ * (((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) / (γ - 1))) =
        (2 * δ ^ (-α) * C₂ * F x * (x ^ γ / (γ - 1))) *
          ((x + n : ℝ) ^ (-(γ - 1)) - (x + ((n + 1 : ℕ) : ℝ)) ^ (-(γ - 1))) := fun _ => by ring
    simp_rw [hfact, ← Finset.mul_sum, htele N]
  rw [hsum_eq]
  have hpow_x : x ^ γ * x ^ (-(γ - 1)) = x := by
    rw [← Real.rpow_add hx0]
    have : γ + -(γ - 1) = 1 := by ring
    rw [this, Real.rpow_one]
  have hsub_le : x ^ (-(γ - 1)) - (x + N : ℝ) ^ (-(γ - 1)) ≤ x ^ (-(γ - 1)) :=
    sub_le_self _ (Real.rpow_nonneg (by positivity) _)
  calc
    2 * δ ^ (-α) * C₂ * F x * (x ^ γ / (γ - 1)) * (x ^ (-(γ - 1)) - (x + N : ℝ) ^ (-(γ - 1)))
        ≤ 2 * δ ^ (-α) * C₂ * F x * (x ^ γ / (γ - 1)) * x ^ (-(γ - 1)) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = 2 * δ ^ (-α) * C₂ * (1 / (γ - 1)) * ((x ^ γ * x ^ (-(γ - 1))) * F x) := by ring
    _ = 2 * δ ^ (-α) * C₂ * (1 / (γ - 1)) * H F x := by rw [hpow_x]; rfl

end SimultaneousEnvelope

#print axioms exp_sub_one_sub_le_rpow_mul_exp
#print axioms exp_neg_sub_one_add_bounds
#print axioms integrable_rpow_service
#print axioms mgf_truncated_service
#print axioms exists_gap_neg_mgf
#print axioms chernoff_interval_services
#print axioms chernoff_interval_gaps
#print axioms envelope_good_event_prob
#print axioms riemann_tail_sum_O_H

end

end FossHalfLoad
