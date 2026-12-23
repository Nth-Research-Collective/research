import Challenge
import TailBounds
import FluidCoeffTwo
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section EquivTailAlgebra

lemma equivTail_refl {R : ℝ → ℝ} (hpos : ∀ᶠ x in atTop, 0 < R x) : equivTail R R := by
  refine ⟨hpos, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hpos] with x hx
  exact (div_self hx.ne').symm

lemma equivTail_symm {P R : ℝ → ℝ} (h : equivTail P R) : equivTail R P := by
  have hPpos : ∀ᶠ x in atTop, 0 < P x := by
    filter_upwards [h.1, h.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hR hr
    have := (lt_div_iff₀ hR).mp hr
    linarith
  refine ⟨hPpos, ?_⟩
  have hinv := h.2.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr' (Eventually.of_forall fun x => inv_div _ _)

lemma equivTail_trans {P Q R : ℝ → ℝ} (h1 : equivTail P Q) (h2 : equivTail Q R) :
    equivTail P R := by
  refine ⟨h2.1, ?_⟩
  have hmul := h1.2.mul h2.2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [h1.1, h2.1] with x hQ hR
  field_simp [hQ.ne', hR.ne']

lemma equivTail_add {P₁ P₂ R₁ R₂ : ℝ → ℝ} (h1 : equivTail P₁ R₁) (h2 : equivTail P₂ R₂) :
    equivTail (fun x => P₁ x + P₂ x) (fun x => R₁ x + R₂ x) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h1.1, h2.1] with x hR1 hR2; linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h1.1, h2.1, Metric.tendsto_nhds.mp h1.2 ε hε,
        Metric.tendsto_nhds.mp h2.2 ε hε] with x hR1 hR2 hm1 hm2
    rw [Real.dist_eq] at hm1 hm2 ⊢
    have h1b := abs_lt.mp hm1
    have h2b := abs_lt.mp hm2
    have hP1_lo : (1 - ε) * R₁ x < P₁ x := by
      have := (lt_div_iff₀ hR1).mp (by linarith : 1 - ε < P₁ x / R₁ x); linarith
    have hP1_hi : P₁ x < (1 + ε) * R₁ x := by
      have := (div_lt_iff₀ hR1).mp (by linarith : P₁ x / R₁ x < 1 + ε); linarith
    have hP2_lo : (1 - ε) * R₂ x < P₂ x := by
      have := (lt_div_iff₀ hR2).mp (by linarith : 1 - ε < P₂ x / R₂ x); linarith
    have hP2_hi : P₂ x < (1 + ε) * R₂ x := by
      have := (div_lt_iff₀ hR2).mp (by linarith : P₂ x / R₂ x < 1 + ε); linarith
    have hsum_pos : 0 < R₁ x + R₂ x := by linarith
    rw [abs_lt]
    constructor
    · have : 1 - ε < (P₁ x + P₂ x) / (R₁ x + R₂ x) := by
        rw [lt_div_iff₀ hsum_pos]; linarith
      linarith
    · have : (P₁ x + P₂ x) / (R₁ x + R₂ x) < 1 + ε := by
        rw [div_lt_iff₀ hsum_pos]; linarith
      linarith

lemma equivTail_congr_right {P R₁ R₂ : ℝ → ℝ} (h : equivTail P R₁)
    (heq : ∀ᶠ x in atTop, R₁ x = R₂ x) : equivTail P R₂ := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, heq] with x h1 h2; rwa [← h2]
  · refine h.2.congr' ?_
    filter_upwards [heq] with x hx; rw [hx]

end EquivTailAlgebra

section LayerCakeAndQuadraticV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact layer-cake identity for the truncated second moment `V(x)` (`foundations.tex` Section 1.4):
    `V(x) = ∫_{t ∈ (0, x]} 2 t P(|X| > t) dt - x^2 P(|X| > x)` for `x ≥ 0`. -/
theorem V_eq_layercake {A B : ℤ → Ω → ℝ} {k : ℕ}
    (hQ : QueueInput μ A B (k : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    let net := fun ω => B 0 ω - (k : ℝ) * A 0 ω
    V μ (A 0) (B 0) (k : ℝ) x =
      (∫ t in Set.Ioc (0 : ℝ) x, 2 * t * (μ {ω | t < |net ω|}).toReal) -
        x ^ (2 : ℕ) * (μ {ω | x < |net ω|}).toReal := by
  intro net
  let f : Ω → ℝ := Set.indicator {ω | |net ω| ≤ x} (fun ω => |net ω|)
  have hm_net : Measurable net := (hQ.measurableB 0).sub (measurable_const.mul (hQ.measurableA 0))
  have hs_le : MeasurableSet {ω | |net ω| ≤ x} :=
    measurableSet_le (continuous_abs.measurable.comp hm_net) measurable_const
  have hm_f : Measurable f := (continuous_abs.measurable.comp hm_net).indicator hs_le
  have hf_nn : 0 ≤ᵐ[μ] f := ae_of_all _ fun ω => by
    by_cases h : ω ∈ {ω | |net ω| ≤ x}
    · simp only [f, Set.indicator_of_mem h]; exact abs_nonneg _
    · simp only [f, Set.indicator_of_notMem h]; exact le_rfl
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ hf_nn hm_f.aemeasurable
    (by norm_num : (0 : ℝ) < 2)
  have hf_sq : ∀ ω, f ω ^ (2 : ℝ) = Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω := by
    intro ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_cases h : ω ∈ {ω | |net ω| ≤ x}
    · simp only [f, Set.indicator_of_mem h, sq_abs]
    · simp only [f, Set.indicator_of_notMem h]; norm_num
  have hV_int : Integrable (Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ))) μ := by
    refine Integrable.of_bound
      ((hm_net.pow_const 2).indicator hs_le).aestronglyMeasurable (x ^ (2 : ℕ))
      (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ {ω | |net ω| ≤ x}
    · simp only [Set.indicator_of_mem h, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · simp only [Set.indicator_of_notMem h, norm_zero]; positivity
  have hV_nn : 0 ≤ᵐ[μ] Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) :=
    ae_of_all _ fun ω => by
      by_cases h : ω ∈ {ω | |net ω| ≤ x}
      · simp only [Set.indicator_of_mem h]; positivity
      · simp only [Set.indicator_of_notMem h]; exact le_rfl
  have hLHS : ENNReal.ofReal (V μ (A 0) (B 0) (k : ℝ) x) =
      ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 : ℝ)) ∂μ := by
    simp_rw [hf_sq]
    exact ofReal_integral_eq_lintegral_ofReal hV_int hV_nn
  -- Rewrite the RHS lintegral on Set.Ioi 0 to Set.Ioc 0 x
  have hset_eq : ∀ t : ℝ, 0 < t →
      {ω | t < f ω} = if t < x then {ω | t < |net ω|} \ {ω | x < |net ω|} else ∅ := by
    intro t ht
    split_ifs with htx
    · ext ω
      simp only [Set.mem_setOf_eq, Set.mem_sdiff, not_lt]
      constructor
      · intro h
        by_cases hle : ω ∈ {ω | |net ω| ≤ x}
        · simp only [f, Set.indicator_of_mem hle] at h
          exact ⟨h, hle⟩
        · simp only [f, Set.indicator_of_notMem hle] at h
          linarith
      · rintro ⟨h1, h2⟩
        have hle : ω ∈ {ω | |net ω| ≤ x} := h2
        simp only [f, Set.indicator_of_mem hle]
        exact h1
    · ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      by_cases hle : ω ∈ {ω | |net ω| ≤ x}
      · simp only [f, Set.indicator_of_mem hle]
        exact hle.trans (le_of_not_gt htx)
      · simp only [f, Set.indicator_of_notMem hle]
        exact ht.le
  have hdiff_meas : ∀ t : ℝ, t ≤ x →
      μ ({ω | t < |net ω|} \ {ω | x < |net ω|}) =
        ENNReal.ofReal ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal) := by
    intro t htx
    have hsub : {ω | x < |net ω|} ⊆ {ω | t < |net ω|} := fun ω h => lt_of_le_of_lt htx h
    have hmeas_gt : MeasurableSet {ω | x < |net ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hm_net)
    rw [measure_sdiff hsub hmeas_gt.nullMeasurableSet (measure_ne_top μ _),
      ← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _),
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top μ _))]
  have hRHS_congr :
      ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < f a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioc (0 : ℝ) x,
        ENNReal.ofReal (2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal)) := by
    have hsub_ioi : Set.Ioc (0 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
    have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < f a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) x, μ {a | t < f a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr_ae ?_
      filter_upwards with t
      by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · by_cases htx : t ≤ x
        · have hmem : t ∈ Set.Ioc (0 : ℝ) x := ⟨ht0, htx⟩
          rw [Set.indicator_of_mem ht0, Set.indicator_of_mem hmem]
        · have hnot : t ∉ Set.Ioc (0 : ℝ) x := fun h => htx h.2
          rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem hnot,
            hset_eq t ht0, if_neg (by linarith), measure_empty, zero_mul]
      · have hnot : t ∉ Set.Ioc (0 : ℝ) x := fun h => ht0 h.1
        rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem hnot]
    rw [hsplit]
    have h_ae_ioc : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) x)),
        ENNReal.ofReal 2 * (μ {a | t < f a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))) =
        ENNReal.ofReal (2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal)) := by
      have hne_x : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) x)), t ≠ x :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_x] with t ht htx_ne
      have htx_lt : t < x := lt_of_le_of_ne ht.2 htx_ne
      rw [hset_eq t ht.1, if_pos htx_lt, hdiff_meas t ht.2]
      have hpow : t ^ ((2 : ℝ) - 1) = t := by norm_num
      rw [hpow]
      have hdiff_nn : 0 ≤ (μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal := by
        have hsub : {ω | x < |net ω|} ⊆ {ω | t < |net ω|} := fun ω h => lt_of_le_of_lt ht.2 h
        have := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        linarith
      rw [← ENNReal.ofReal_mul hdiff_nn, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hmeas_g : AEMeasurable (fun t : ℝ => μ {a | t < f a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)))
        (volume.restrict (Set.Ioc (0 : ℝ) x)) := by
      have hanti : Antitone (fun t : ℝ => μ {a | t < f a}) := fun s t hst =>
        measure_mono (fun ω h => lt_of_le_of_lt hst h)
      exact (hanti.measurable.mul (measurable_id.pow_const _ |>.ennreal_ofReal)).aemeasurable
    rw [← lintegral_const_mul'' _ hmeas_g]
    exact lintegral_congr_ae h_ae_ioc
  -- Convert back from ENNReal to ℝ
  have hanti_tabs : Antitone (fun t : ℝ => (μ {ω | t < |net ω|}).toReal) := fun s t hst =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun ω h => lt_of_le_of_lt hst h))
  have hint1 : IntegrableOn (fun t : ℝ => 2 * t * (μ {ω | t < |net ω|}).toReal) (Set.Ioc 0 x) volume := by
    have hm : Measurable (fun t : ℝ => 2 * t * (μ {ω | t < |net ω|}).toReal) :=
      (measurable_const.mul measurable_id).mul hanti_tabs.measurable
    have hbd : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) x)),
        ‖2 * t * (μ {ω | t < |net ω|}).toReal‖ ≤ 2 * x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.1]) ENNReal.toReal_nonneg)]
      have hle1 : (μ {ω | t < |net ω|}).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {ω | t < |net ω|}))
        simpa using this
      nlinarith [ht.1, ht.2]
    exact Integrable.of_bound hm.aestronglyMeasurable (2 * x) hbd
  have hint2 : IntegrableOn (fun t : ℝ => 2 * t * (μ {ω | x < |net ω|}).toReal) (Set.Ioc 0 x) volume :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_sub : IntegrableOn (fun t : ℝ =>
      2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal)) (Set.Ioc 0 x) volume := by
    refine (hint1.sub hint2).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hnn_sub : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) x)]
      (fun t : ℝ => 2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hle : (μ {ω | x < |net ω|}).toReal ≤ (μ {ω | t < |net ω|}).toReal := hanti_tabs ht.2
    exact mul_nonneg (by linarith [ht.1]) (by linarith)
  have hEQ : ENNReal.ofReal (V μ (A 0) (B 0) (k : ℝ) x) =
      ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) x,
        2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal)) := by
    rw [hLHS, hlayer, hRHS_congr, ← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub]
  have hV_nonneg : 0 ≤ V μ (A 0) (B 0) (k : ℝ) x := integral_nonneg_of_ae hV_nn
  have hI_nonneg : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) x,
      2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal) :=
    integral_nonneg_of_ae hnn_sub
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hV_nonneg hI_nonneg).mp hEQ
  rw [hreal_eq]
  have hcongr : ∫ t in Set.Ioc (0 : ℝ) x,
      2 * t * ((μ {ω | t < |net ω|}).toReal - (μ {ω | x < |net ω|}).toReal) =
      ∫ t in Set.Ioc (0 : ℝ) x,
        (2 * t * (μ {ω | t < |net ω|}).toReal - 2 * t * (μ {ω | x < |net ω|}).toReal) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t _ => by ring)
  rw [hcongr, integral_sub hint1 hint2]
  have hpiece2 : ∫ t in Set.Ioc (0 : ℝ) x, 2 * t * (μ {ω | x < |net ω|}).toReal =
      x ^ (2 : ℕ) * (μ {ω | x < |net ω|}).toReal := by
    rw [integral_mul_const, integral_const_mul, ← intervalIntegral.integral_of_le hx, integral_id]
    ring
  rw [hpiece2]

/-- If `F(x) ~ c * x^(-2)` (`0 < c`) with unit load and light gap tail, then
    `V(x) ~ 2 * c * Real.log x` (`summation.tex` Section 6). -/
theorem V_asymp_quadratic {A B : ℤ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hQ : QueueInput μ A B 1)
    (hF_quad : equivTail (tail μ (B 0)) (fun x => c * x ^ (-2 : ℝ)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    equivTail (V μ (A 0) (B 0) 1) (fun x => 2 * c * Real.log x) := by
  have hF_reg : RegularServiceTail 2 (tail μ (B 0)) := by
    refine ⟨fun x => tail μ (B 0) x * x ^ (2 : ℝ), ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hF_quad.1,
          hF_quad.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx0 hR hr
      have hFx_pos : 0 < tail μ (B 0) x := by
        have := (lt_div_iff₀ hR).mp hr; linarith
      exact mul_pos hFx_pos (Real.rpow_pos_of_pos hx0 2)
    · intro u hu
      have hlim : Tendsto (fun x => tail μ (B 0) x * x ^ (2 : ℝ)) atTop (𝓝 c) := by
        have h1 := hF_quad.2.const_mul c
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
        have hp : x ^ (-2 : ℝ) = (x ^ (2 : ℝ))⁻¹ := Real.rpow_neg hx0.le 2
        rw [hp]
        field_simp [hc.ne', (Real.rpow_pos_of_pos hx0 2).ne']
      have hnum := hlim.comp (tendsto_id.const_mul_atTop hu)
      have hdiv := hnum.div hlim hc.ne'
      rw [div_self hc.ne'] at hdiv
      exact hdiv.congr' (Eventually.of_forall fun _ => rfl)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [← mul_assoc, mul_comm (x ^ (-2 : ℝ)), mul_assoc, ← Real.rpow_add hx0]
      simp
  have htabs_F := net_abs_tail_equiv (k := 1) (α := 2) zero_lt_one (by norm_num)
    (by simpa using hQ) hF_reg hlight
  have htabs_quad : equivTail (fun x => (μ {ω | x < |B 0 ω - 1 * A 0 ω|}).toReal)
      (fun x => c * x ^ (-2 : ℝ)) := by
    have := equivTail_trans htabs_F hF_quad
    simpa using this
  let net := fun ω => B 0 ω - 1 * A 0 ω
  let tabs := fun u : ℝ => (μ {ω | u < |net ω|}).toReal
  have hlog_pos : ∀ᶠ x in atTop, 0 < 2 * c * Real.log x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    exact mul_pos (by positivity) (Real.log_pos hx1)
  refine ⟨hlog_pos, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose M > 1 so that for t ≥ M, (1 - ε/4) * c / t^2 ≤ tabs t ≤ (1 + ε/4) * c / t^2
  have hratio_ev : ∀ᶠ t in atTop,
      1 < t ∧ (1 - ε / 4) * (c * t ^ (-2 : ℝ)) ≤ tabs t ∧
      tabs t ≤ (1 + ε / 4) * (c * t ^ (-2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), htabs_quad.1,
        Metric.tendsto_nhds.mp htabs_quad.2 (ε / 4) (by linarith)] with t ht1 hRt hdist
    rw [Real.dist_eq] at hdist
    have hb := abs_lt.mp hdist
    refine ⟨ht1, ?_, ?_⟩
    · have := (lt_div_iff₀ hRt).mp (by linarith : 1 - ε / 4 < tabs t / (c * t ^ (-2 : ℝ)))
      linarith
    · have := (div_lt_iff₀ hRt).mp (by linarith : tabs t / (c * t ^ (-2 : ℝ)) < 1 + ε / 4)
      linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp hratio_ev
  have hM1 : 1 < M := (hM M le_rfl).1
  have hM0 : 0 < M := lt_trans zero_lt_one hM1
  -- Fixed boundary terms are O(1), hence o(2 c log x)
  have hinv_log : Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hK_bound : ∀ᶠ x in atTop,
      (M ^ (2 : ℕ) + 2 * c * Real.log M + (1 + ε / 4) * c) / (2 * c * Real.log x) < ε / 2 := by
    have hlim : Tendsto (fun x : ℝ =>
        (M ^ (2 : ℕ) + 2 * c * Real.log M + (1 + ε / 4) * c) / (2 * c) * (1 / Real.log x))
        atTop (𝓝 0) := by
      simpa using hinv_log.const_mul ((M ^ (2 : ℕ) + 2 * c * Real.log M + (1 + ε / 4) * c) / (2 * c))
    filter_upwards [hlim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))] with x hx
    have hrew : (M ^ (2 : ℕ) + 2 * c * Real.log M + (1 + ε / 4) * c) / (2 * c) * (1 / Real.log x) =
        (M ^ (2 : ℕ) + 2 * c * Real.log M + (1 + ε / 4) * c) / (2 * c * Real.log x) := by ring
    rwa [← hrew]
  filter_upwards [eventually_gt_atTop M, hK_bound] with x hxM hKx
  have hx0 : 0 < x := lt_trans hM0 hxM
  have hx1 : 1 < x := lt_trans hM1 hxM
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hV_eq : V μ (A 0) (B 0) 1 x =
      (∫ t in Set.Ioc (0 : ℝ) x, 2 * t * tabs t) - x ^ (2 : ℕ) * tabs x := by
    simpa [net, tabs] using V_eq_layercake (k := 1) (by simpa using hQ) hx0.le
  -- Split ∫_{(0, x]} = ∫_{(0, M]} + ∫_{(M, x]}
  have hanti_tabs : Antitone tabs := fun s t hst =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun ω h => lt_of_le_of_lt hst h))
  have hint_full : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntegrableOn (fun t : ℝ => 2 * t * tabs t) (Set.Ioc a b) volume := by
    intro a b ha hab
    have hm : Measurable (fun t : ℝ => 2 * t * tabs t) :=
      (measurable_const.mul measurable_id).mul hanti_tabs.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * b) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.1]) ENNReal.toReal_nonneg)]
    have hle1 : tabs t ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {ω | t < |net ω|}))
      simpa using this
    nlinarith [ht.1, ht.2]
  have hsplit_Ioc : Set.Ioc (0 : ℝ) x = Set.Ioc (0 : ℝ) M ∪ Set.Ioc M x := by
    ext t; simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · intro ⟨h0, h1⟩
      by_cases h : t ≤ M
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, h1.trans hxM.le⟩
      · exact ⟨lt_trans hM0 h0, h1⟩
  have hdisj_Ioc : Disjoint (Set.Ioc (0 : ℝ) M) (Set.Ioc M x) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
  have hint_split : ∫ t in Set.Ioc (0 : ℝ) x, 2 * t * tabs t =
      (∫ t in Set.Ioc (0 : ℝ) M, 2 * t * tabs t) + (∫ t in Set.Ioc M x, 2 * t * tabs t) := by
    rw [hsplit_Ioc, setIntegral_union hdisj_Ioc measurableSet_Ioc
      (hint_full 0 M le_rfl hM0.le) (hint_full M x hM0.le hxM.le)]
  -- Bound ∫_{(0, M]} between 0 and M^2
  have hI0M_lo : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) M, 2 * t * tabs t :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => mul_nonneg (by linarith [ht.1]) ENNReal.toReal_nonneg)
  have hI0M_hi : ∫ t in Set.Ioc (0 : ℝ) M, 2 * t * tabs t ≤ M ^ (2 : ℕ) := by
    have h1 : ∫ t in Set.Ioc (0 : ℝ) M, 2 * t * tabs t ≤ ∫ t in Set.Ioc (0 : ℝ) M, 2 * t := by
      refine setIntegral_mono_on (hint_full 0 M le_rfl hM0.le)
        ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) measurableSet_Ioc (fun t ht => ?_)
      have hle1 : tabs t ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {ω | t < |net ω|}))
        simpa using this
      nlinarith [ht.1]
    have h2 : ∫ t in Set.Ioc (0 : ℝ) M, 2 * t = M ^ (2 : ℕ) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hM0.le, integral_id]; ring
    linarith
  -- Evaluate ∫_{(M, x]} 2 * c * t⁻¹ = 2 * c * (log x - log M)
  have hinv_int : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc M x) volume :=
    (continuousOn_inv₀.mono (fun t ht => ne_of_gt (lt_of_lt_of_le hM0 ht.1))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hinv_eval : ∫ t in Set.Ioc M x, t⁻¹ = Real.log x - Real.log M := by
    rw [← intervalIntegral.integral_of_le hxM.le,
      integral_inv_of_pos hM0 hx0, Real.log_div hx0.ne' hM0.ne']
  have hIMx_lo : (1 - ε / 4) * (2 * c) * (Real.log x - Real.log M) ≤
      ∫ t in Set.Ioc M x, 2 * t * tabs t := by
    have h1 : ∫ t in Set.Ioc M x, ((1 - ε / 4) * (2 * c)) * t⁻¹ ≤
        ∫ t in Set.Ioc M x, 2 * t * tabs t := by
      refine setIntegral_mono_on (hinv_int.const_mul _) (hint_full M x hM0.le hxM.le)
        measurableSet_Ioc (fun t ht => ?_)
      have ht0 : 0 < t := lt_trans hM0 ht.1
      have htb := (hM t ht.1.le).2.1
      have hpow : t * t ^ (-2 : ℝ) = t⁻¹ := by
        rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [ht0.ne']
      calc
        ((1 - ε / 4) * (2 * c)) * t⁻¹ = 2 * t * ((1 - ε / 4) * (c * t ^ (-2 : ℝ))) := by
          rw [← hpow]; ring
        _ ≤ 2 * t * tabs t := mul_le_mul_of_nonneg_left htb (by linarith)
    rwa [integral_const_mul, hinv_eval] at h1
  have hIMx_hi : ∫ t in Set.Ioc M x, 2 * t * tabs t ≤
      (1 + ε / 4) * (2 * c) * (Real.log x - Real.log M) := by
    have h1 : ∫ t in Set.Ioc M x, 2 * t * tabs t ≤
        ∫ t in Set.Ioc M x, ((1 + ε / 4) * (2 * c)) * t⁻¹ := by
      refine setIntegral_mono_on (hint_full M x hM0.le hxM.le) (hinv_int.const_mul _)
        measurableSet_Ioc (fun t ht => ?_)
      have ht0 : 0 < t := lt_trans hM0 ht.1
      have htb := (hM t ht.1.le).2.2
      have hpow : t * t ^ (-2 : ℝ) = t⁻¹ := by
        rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [ht0.ne']
      calc
        2 * t * tabs t ≤ 2 * t * ((1 + ε / 4) * (c * t ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left htb (by linarith)
        _ = ((1 + ε / 4) * (2 * c)) * t⁻¹ := by rw [← hpow]; ring
    rwa [integral_const_mul, hinv_eval] at h1
  -- Bound x^2 * tabs x ∈ [0, (1 + ε/4) * c]
  have hx2_hi : x ^ (2 : ℕ) * tabs x ≤ (1 + ε / 4) * c := by
    have hxb := (hM x hxM.le).2.2
    have hpow : x ^ (2 : ℕ) * x ^ (-2 : ℝ) = 1 := by
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hx0.ne']
    calc
      x ^ (2 : ℕ) * tabs x ≤ x ^ (2 : ℕ) * ((1 + ε / 4) * (c * x ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hxb (sq_nonneg x)
      _ = (1 + ε / 4) * c * (x ^ (2 : ℕ) * x ^ (-2 : ℝ)) := by ring
      _ = (1 + ε / 4) * c := by rw [hpow, mul_one]
  have hx2_nn : 0 ≤ x ^ (2 : ℕ) * tabs x := mul_nonneg (sq_nonneg x) ENNReal.toReal_nonneg
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hden_pos : 0 < 2 * c * Real.log x := by positivity
  -- Assemble |V(x) / (2 c log x) - 1| < ε
  rw [Real.dist_eq, abs_lt]
  have hKx_mul : M ^ (2 : ℕ) + 2 * c * Real.log M + (1 + ε / 4) * c < (ε / 2) * (2 * c * Real.log x) :=
    (div_lt_iff₀ hden_pos).mp hKx
  constructor
  · have hlo : (1 - ε) * (2 * c * Real.log x) < V μ (A 0) (B 0) 1 x := by
      have h1 : (1 - ε / 4) * (2 * c) * Real.log M ≤ 2 * c * Real.log M := by
        have hpos_diff : 0 ≤ (ε / 4) * (2 * c) * Real.log M := by positivity
        linarith
      have hM2_nn : 0 ≤ M ^ (2 : ℕ) := sq_nonneg M
      nlinarith [hV_eq, hint_split, hI0M_lo, hIMx_lo, hx2_hi, hKx_mul, h1, hM2_nn]
    have := (lt_div_iff₀ hden_pos).mpr hlo
    linarith
  · have hhi : V μ (A 0) (B 0) 1 x < (1 + ε) * (2 * c * Real.log x) := by
      have h1 : 0 ≤ (1 + ε / 4) * (2 * c) * Real.log M := by positivity
      have h2 : 0 ≤ (1 + ε / 4) * c := by positivity
      have h3 : 0 ≤ 2 * c * Real.log M := by positivity
      nlinarith [hV_eq, hint_split, hI0M_hi, hIMx_hi, hx2_nn, hKx_mul, h1, h2, h3]
    have := (div_lt_iff₀ hden_pos).mpr hhi
    linarith

end LayerCakeAndQuadraticV

section HalfLoadReduction

/-- Exact quadratic `3 c^2 x^(-2) log x` evaluation from the `α = 2` boundary formula
    (`summation.tex` Section 6). -/
theorem halfLoad_quadratic_eval {F Vfn : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hanti : Antitone F)
    (hF : equivTail F (fun x => c * x ^ (-2 : ℝ)))
    (hV : equivTail Vfn (fun x => 2 * c * Real.log x)) :
    let time := T 2 F Vfn
    equivTail (fun x => F x * (∫ u in x..time x, H F u) + H F (time x))
      (fun x => 3 * c ^ (2 : ℕ) * x ^ (-2 : ℝ) * Real.log x) := by
  intro time
  have htime_eq : ∀ x, time x = x ^ (2 : ℕ) / Vfn x := by
    intro x; simp [time, T]
  -- Step 1: time x ~ x^2 / (2 c log x) and time x → ∞
  have htime_asymp : equivTail time (fun x => x ^ (2 : ℕ) / (2 * c * Real.log x)) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hlog : 0 < Real.log x := Real.log_pos hx1
      positivity
    · have hinv := hV.2.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), hV.1] with x hx1 hVx
      have hlog : 0 < Real.log x := Real.log_pos hx1
      rw [htime_eq x]
      have hx0 : x ≠ 0 := by linarith
      have h2c : 2 * c * Real.log x ≠ 0 := by positivity
      field_simp [hx0, h2c]
  have hlog_div_id : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
      tendsto_atTop.mpr (fun M => eventually_atTop.mpr ⟨max M 0 ^ (2 : ℕ), fun x hx => by
        have h1 : max M 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right M 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left M 0).trans h1⟩)
    have hhi : Tendsto (fun x : ℝ => 2 / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    refine squeeze_zero' ?_ ?_ hhi
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      exact div_nonneg (Real.log_pos hx1).le (by linarith)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hx0 : 0 < x := by linarith
      have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have : Real.log (Real.sqrt x ^ (2 : ℕ)) = 2 * Real.log (Real.sqrt x) := by
          rw [Real.log_pow]; norm_num
        rwa [Real.sq_sqrt hx0.le] at this
      have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
        (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
      have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      rw [hlog_sq]
      calc
        2 * Real.log (Real.sqrt x) / x ≤ 2 * Real.sqrt x / x :=
          div_le_div_of_nonneg_right (by linarith) hx0.le
        _ = 2 / Real.sqrt x := by
          rw [div_eq_div_iff hx0.ne' hs0.ne']
          linarith [Real.mul_self_sqrt hx0.le]
  have htime_atTop : Tendsto time atTop atTop := by
    have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := hlog_div_id
    have hbase : Tendsto (fun x : ℝ => x ^ (2 : ℕ) / (2 * c * Real.log x)) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      let δ : ℝ := 1 / (2 * c * (max M 1))
      have hδ : 0 < δ := by
        have : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        positivity
      filter_upwards [eventually_gt_atTop (1 : ℝ),
          hdiv.eventually (Iio_mem_nhds hδ)] with x hx1 hlogx
      have hx0 : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have h1 : Real.log x < δ * x := (div_lt_iff₀ hx0).mp hlogx
      have hden : 0 < 2 * c * Real.log x := by positivity
      rw [le_div_iff₀ hden]
      have hM_le : M ≤ max M 1 := le_max_left M 1
      have hm_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have h2 : M * (2 * c * Real.log x) ≤ (max M 1) * (2 * c * (δ * x)) := by
        have h2a : M * (2 * c * Real.log x) ≤ (max M 1) * (2 * c * Real.log x) :=
          mul_le_mul_of_nonneg_right hM_le hden.le
        have h2b : (max M 1) * (2 * c * Real.log x) ≤ (max M 1) * (2 * c * (δ * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le (by positivity)) hm_pos.le
        exact h2a.trans h2b
      have h3 : (max M 1) * (2 * c * (δ * x)) = x := by
        simp only [δ]; field_simp [hc.ne', hm_pos.ne']
      have h4 : x ≤ x ^ (2 : ℕ) := by nlinarith
      linarith
    rw [tendsto_atTop]
    intro M
    filter_upwards [hbase.eventually_ge_atTop (2 * max M 0), htime_asymp.1,
        htime_asymp.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hbx hRx hr
    have h1 := (lt_div_iff₀ hRx).mp hr
    have hM0 : M ≤ max M 0 := le_max_left M 0
    linarith
  -- Step 2: H F (time x) ~ 2 c^2 x^(-2) log x
  have hHT : equivTail (fun x => H F (time x))
      (fun x => 2 * c ^ (2 : ℕ) * x ^ (-2 : ℝ) * Real.log x) := by
    have hF_time : Tendsto (fun x => F (time x) / (c * (time x) ^ (-2 : ℝ))) atTop (𝓝 1) :=
      hF.2.comp htime_atTop
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hlog : 0 < Real.log x := Real.log_pos hx1
      have hp : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    · have hinv_t : Tendsto (fun x => (x ^ (2 : ℕ) / (2 * c * Real.log x)) / time x) atTop (𝓝 1) := by
        have h1 := htime_asymp.2.inv₀ one_ne_zero
        rw [inv_one] at h1
        exact h1.congr' (Eventually.of_forall fun _ => inv_div _ _)
      have hprod : Tendsto (fun x =>
          (F (time x) / (c * (time x) ^ (-2 : ℝ))) *
          ((x ^ (2 : ℕ) / (2 * c * Real.log x)) / time x)) atTop (𝓝 (1 * 1)) :=
        hF_time.mul hinv_t
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), htime_atTop.eventually_gt_atTop (0 : ℝ)] with x hx1 htx0
      have hx0 : 0 < x := by linarith
      have hlog : 0 < Real.log x := Real.log_pos hx1
      have hpow_t : (time x) ^ (-2 : ℝ) = ((time x) ^ (2 : ℕ))⁻¹ := by
        rw [Real.rpow_neg htx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hpow_x : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      unfold H
      rw [hpow_t, hpow_x]
      field_simp [hc.ne', htx0.ne', hx0.ne', hlog.ne']
  -- Step 3: log (time x / x) / log x → 1
  have hlog_ratio : Tendsto (fun x => (Real.log (time x) - Real.log x) / Real.log x) atTop (𝓝 1) := by
    have hlog_log : Tendsto (fun x : ℝ => Real.log (2 * c * Real.log x) / Real.log x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log (2 * c * y) / y) atTop (𝓝 0) := by
        have hsplit : Tendsto (fun y : ℝ => Real.log (2 * c) / y + Real.log y / y) atTop (𝓝 (0 + 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add hlog_div_id
        rw [add_zero] at hsplit
        refine hsplit.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy0
        rw [Real.log_mul (by positivity) hy0.ne', add_div]
      exact h1.comp Real.tendsto_log_atTop
    have hlog_err : Tendsto (fun x : ℝ =>
        Real.log (time x / (x ^ (2 : ℕ) / (2 * c * Real.log x))) / Real.log x) atTop (𝓝 0) := by
      have hnum : Tendsto (fun x => Real.log (time x / (x ^ (2 : ℕ) / (2 * c * Real.log x))))
          atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp htime_asymp.2
      rw [Real.log_one] at hnum
      exact hnum.div_atTop Real.tendsto_log_atTop
    have hcomb : Tendsto (fun x => 1 +
        Real.log (time x / (x ^ (2 : ℕ) / (2 * c * Real.log x))) / Real.log x -
        Real.log (2 * c * Real.log x) / Real.log x) atTop (𝓝 (1 + 0 - 0)) :=
      (tendsto_const_nhds.add hlog_err).sub hlog_log
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), htime_atTop.eventually_gt_atTop (0 : ℝ)] with x hx1 htx0
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hbase_pos : 0 < x ^ (2 : ℕ) / (2 * c * Real.log x) := by positivity
    rw [Real.log_div htx0.ne' hbase_pos.ne', Real.log_div (pow_ne_zero 2 hx0.ne') (by positivity),
      Real.log_pow]
    push_cast
    field_simp [hlog_pos.ne']
    ring
  -- Step 4: F(x) * ∫ u in x..time x, H F u ~ c^2 x^(-2) log x
  have hInt : equivTail (fun x => F x * (∫ u in x..time x, H F u))
      (fun x => c ^ (2 : ℕ) * x ^ (-2 : ℝ) * Real.log x) := by
    have hH_equiv : equivTail (H F) (fun u => c * u⁻¹) := by
      refine ⟨?_, ?_⟩
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu0; positivity
      · refine hF.2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu0
        have hpow : u ^ (-2 : ℝ) = (u ^ (2 : ℕ))⁻¹ := by
          rw [Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        unfold H
        rw [hpow]
        field_simp [hc.ne', hu0.ne']
    have hint_ratio : Tendsto (fun x => (∫ u in x..time x, H F u) / (c * Real.log x)) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hH_ev : ∀ᶠ u in atTop,
          (1 - ε / 4) * (c * u⁻¹) ≤ H F u ∧ H F u ≤ (1 + ε / 4) * (c * u⁻¹) := by
        filter_upwards [hH_equiv.1, Metric.tendsto_nhds.mp hH_equiv.2 (ε / 4) (by linarith)]
          with u hRu hdist
        rw [Real.dist_eq] at hdist
        have hb := abs_lt.mp hdist
        exact ⟨by have hlt : 1 - ε / 4 < H F u / (c * u⁻¹) := by linarith
                  have := (lt_div_iff₀ hRu).mp hlt; linarith,
          by have hlt : H F u / (c * u⁻¹) < 1 + ε / 4 := by linarith
             have := (div_lt_iff₀ hRu).mp hlt; linarith⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp hH_ev
      have htime_gt_x : ∀ᶠ x in atTop, x ≤ time x := by
        filter_upwards [eventually_gt_atTop (1 : ℝ),
            hlog_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
            htime_atTop.eventually_gt_atTop (0 : ℝ)] with x hx1 hlr htx0
        have hlog_pos : 0 < Real.log x := Real.log_pos hx1
        have hsub : 0 < Real.log (time x) - Real.log x := by
          have := (lt_div_iff₀ hlog_pos).mp hlr; linarith
        exact le_of_lt ((Real.log_lt_log_iff (by linarith) htx0).mp (by linarith))
      filter_upwards [eventually_ge_atTop (max M 2), htime_gt_x,
          Metric.tendsto_nhds.mp hlog_ratio (min (ε / 4) (1 / 2))
            (lt_min (by linarith) (by norm_num))] with x hx hxt hlr
      have hxM : M ≤ x := (le_max_left M 2).trans hx
      have hx2 : 2 ≤ x := (le_max_right M 2).trans hx
      have hx0 : 0 < x := by linarith
      have htx0 : 0 < time x := lt_of_lt_of_le hx0 hxt
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hH_int : IntervalIntegrable (H F) volume x (time x) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxt]
        have hm : Measurable (H F) := measurable_id.mul hanti.measurable
        refine Integrable.of_bound hm.aestronglyMeasurable ((|1 - ε / 4| + |1 + ε / 4|) * c * x⁻¹) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu0 : 0 < u := lt_trans hx0 hu.1
        have hlo := (hM u (hxM.trans hu.1.le)).1
        have hhi := (hM u (hxM.trans hu.1.le)).2
        have hu_inv : u⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hu.1.le
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h1 : -|1 - ε / 4| ≤ 1 - ε / 4 := neg_abs_le _
          have h2 : -(|1 - ε / 4| + |1 + ε / 4|) ≤ 1 - ε / 4 := by linarith [abs_nonneg (1 + ε / 4)]
          have h3 : -(|1 - ε / 4| + |1 + ε / 4|) * (c * x⁻¹) ≤ -(|1 - ε / 4| + |1 + ε / 4|) * (c * u⁻¹) := by
            have : (|1 - ε / 4| + |1 + ε / 4|) * (c * u⁻¹) ≤ (|1 - ε / 4| + |1 + ε / 4|) * (c * x⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_inv hc.le) (by positivity)
            linarith
          have h4 : -(|1 - ε / 4| + |1 + ε / 4|) * (c * u⁻¹) ≤ (1 - ε / 4) * (c * u⁻¹) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          linarith
        · have h1 : 1 + ε / 4 ≤ |1 - ε / 4| + |1 + ε / 4| := by
            linarith [le_abs_self (1 + ε / 4), abs_nonneg (1 - ε / 4)]
          have h2 : (1 + ε / 4) * (c * u⁻¹) ≤ (|1 - ε / 4| + |1 + ε / 4|) * (c * x⁻¹) := by
            exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_inv hc.le) (by positivity))
          linarith
      have hinv_ii : IntervalIntegrable (fun u : ℝ => u⁻¹) volume x (time x) :=
        intervalIntegral.intervalIntegrable_inv (fun u hu => ne_of_gt (by
          rw [Set.uIcc_of_le hxt] at hu; exact lt_of_lt_of_le hx0 hu.1)) continuousOn_id
      have hinv_val : ∫ u in x..time x, u⁻¹ = Real.log (time x) - Real.log x := by
        rw [integral_inv_of_pos hx0 htx0, Real.log_div htx0.ne' hx0.ne']
      have hI_lo : (1 - ε / 4) * c * (Real.log (time x) - Real.log x) ≤ ∫ u in x..time x, H F u := by
        have h1 : ∫ u in x..time x, ((1 - ε / 4) * c) * u⁻¹ ≤ ∫ u in x..time x, H F u :=
          intervalIntegral.integral_mono_on hxt (hinv_ii.const_mul _) hH_int (fun u hu => by
            have := (hM u (hxM.trans hu.1)).1; linarith)
        rwa [intervalIntegral.integral_const_mul, hinv_val] at h1
      have hI_hi : ∫ u in x..time x, H F u ≤ (1 + ε / 4) * c * (Real.log (time x) - Real.log x) := by
        have h1 : ∫ u in x..time x, H F u ≤ ∫ u in x..time x, ((1 + ε / 4) * c) * u⁻¹ :=
          intervalIntegral.integral_mono_on hxt hH_int (hinv_ii.const_mul _) (fun u hu => by
            have := (hM u (hxM.trans hu.1)).2; linarith)
        rwa [intervalIntegral.integral_const_mul, hinv_val] at h1
      rw [Real.dist_eq] at hlr ⊢
      have hlrb := abs_lt.mp hlr
      have hlr_lo : 1 - min (ε / 4) (1 / 2) < (Real.log (time x) - Real.log x) / Real.log x := by
        linarith
      have hlr_hi : (Real.log (time x) - Real.log x) / Real.log x < 1 + min (ε / 4) (1 / 2) := by
        linarith
      have hc_log : 0 < c * Real.log x := by positivity
      have hrat_lo : (1 - ε / 4) * ((Real.log (time x) - Real.log x) / Real.log x) ≤
          (∫ u in x..time x, H F u) / (c * Real.log x) := by
        rw [le_div_iff₀ hc_log]
        have : (1 - ε / 4) * ((Real.log (time x) - Real.log x) / Real.log x) * (c * Real.log x) =
            (1 - ε / 4) * c * (Real.log (time x) - Real.log x) := by field_simp [hlog_pos.ne']
        linarith
      have hrat_hi : (∫ u in x..time x, H F u) / (c * Real.log x) ≤
          (1 + ε / 4) * ((Real.log (time x) - Real.log x) / Real.log x) := by
        rw [div_le_iff₀ hc_log]
        have : (1 + ε / 4) * ((Real.log (time x) - Real.log x) / Real.log x) * (c * Real.log x) =
            (1 + ε / 4) * c * (Real.log (time x) - Real.log x) := by field_simp [hlog_pos.ne']
        linarith
      set R := (Real.log (time x) - Real.log x) / Real.log x
      have hR_ge : 1 - ε / 4 < R := lt_of_le_of_lt (by linarith [min_le_left (ε / 4) (1 / 2)]) hlr_lo
      have hR_le : R < 1 + ε / 4 := lt_of_lt_of_le hlr_hi (by linarith [min_le_left (ε / 4) (1 / 2)])
      have hR_pos : 0 < R := lt_of_le_of_lt (by linarith [min_le_right (ε / 4) (1 / 2)]) hlr_lo
      have hR_le2 : R ≤ 3 / 2 := le_of_lt (lt_of_lt_of_le hlr_hi (by linarith [min_le_right (ε / 4) (1 / 2)]))
      rw [abs_lt]
      constructor <;> nlinarith
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hlog : 0 < Real.log x := Real.log_pos hx1
      have hp : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    · have hmul := hF.2.mul hint_ratio
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hx0 : 0 < x := by linarith
      have hlog : 0 < Real.log x := Real.log_pos hx1
      have hp : x ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      field_simp [hc.ne', hlog.ne', hp]
  -- Step 5: add the two equivalents (c^2 + 2 c^2 = 3 c^2)
  have hsum := equivTail_add hInt hHT
  refine equivTail_congr_right hsum (Eventually.of_forall fun x => ?_)
  ring

/-- Complete reduction from `integerTails 2 1 α` to `halfLoadTails α` (`summation.tex` Section 6):
    holds for every `α > 1` given `criticalMoment ν 1 2 = 1` when `α = 2`. -/
theorem halfLoadTails_of_integerTails {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℤ → Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hQ : QueueInput μ A B 1)
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    {ν : Measure Path} {delay : ℝ → ℝ}
    (hM2 : α = 2 → criticalMoment ν 1 2 = 1)
    (hint : integerTails 2 1 α ν (tail μ (B 0)) (T α (tail μ (B 0)) (V μ (A 0) (B 0) 1)) delay) :
    halfLoadTails α ν (tail μ (B 0)) (T α (tail μ (B 0)) (V μ (A 0) (B 0) 1)) delay := by
  let F := tail μ (B 0)
  let Vfn := V μ (A 0) (B 0) 1
  let time := T α F Vfn
  let β := α - 1
  have hβ_pos : 0 < β := by simp only [β]; linarith
  have heq_int := hint.2.2
  -- Simplify integerTails 2 1 α
  have hmain : equivTail delay (fun x =>
      if α < 2 then criticalMoment ν 1 (α * β) / β * H F (time x)
      else if α = 2 then F x * (∫ u in x..time x, H F u) + H F (time x)
      else (1 / (β * (β - 1)) + 1 / β ^ (2 : ℕ)) * H F x ^ (2 : ℕ) +
        criticalMoment ν 1 (2 * β) / β * H F (time x)) := by
    refine equivTail_congr_right heq_int (Eventually.of_forall fun x => ?_)
    have hm : (2 : ℕ) - 1 = 1 := rfl
    dsimp only
    rw [hm]
    simp only [Nat.cast_one, one_mul, ↓reduceIte]
    by_cases hlt : α < 2
    · have hp_lt : α - 1 < 1 := by linarith
      have hmin : min α 2 = α := min_eq_left hlt.le
      rw [if_pos hp_lt, if_pos hlt]
      simp only [Jterm, bm, hmin, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_zero,
        mul_one, one_mul, pow_one, div_one, β, F, Vfn, time]
      ring
    · by_cases heq2 : α = 2
      · subst heq2
        have hM := hM2 rfl
        rw [if_neg (by norm_num : ¬ ((2 : ℝ) - 1 < 1)),
          if_pos (by norm_num : (2 : ℝ) - 1 = 1),
          if_neg (by norm_num : ¬ ((2 : ℝ) < 2)),
          if_pos (rfl : (2 : ℝ) = 2)]
        simp only [Iterm, Jterm, bm, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_zero,
          pow_one, mul_one, one_mul, div_one, F, Vfn, time]
        norm_num [hM]
      · have hgt2 : 2 < α := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq2)
        have hp_gt : 1 < α - 1 := by linarith
        have hC2 := fluidCoefficient_two_one_eq hgt2
        have hC2_nn : 0 ≤ 1 / (β * (β - 1)) + 1 / β ^ (2 : ℕ) := by
          have : 0 < β - 1 := by simp only [β]; linarith
          positivity
        have hC2_toReal : (fluidCoefficient 2 1 α 2).toReal =
            1 / (β * (β - 1)) + 1 / β ^ (2 : ℕ) := by
          rw [hC2, ENNReal.toReal_ofReal hC2_nn]
        have hmin : min α 2 = 2 := min_eq_right hgt2.le
        rw [if_neg (not_lt.mpr hp_gt.le), if_neg (ne_of_gt hp_gt), if_neg hlt, if_neg heq2]
        simp only [Jterm, bm, hmin, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_zero,
          pow_one, mul_one, one_mul, div_one, Nat.reduceAdd, hC2_toReal, β, F, Vfn, time]
        ring
  refine ⟨hmain, ?_⟩
  intro hα2 c hc hF_quad
  subst hα2
  have hmain2 : equivTail delay (fun x => F x * (∫ u in x..T 2 F Vfn x, H F u) + H F (T 2 F Vfn x)) := by
    simpa [time] using hmain
  have hV_quad := V_asymp_quadratic hc hQ hF_quad hlight
  have hquad := halfLoad_quadratic_eval hc (tail_antitone μ (B 0)) hF_quad hV_quad
  exact equivTail_trans hmain2 hquad

end HalfLoadReduction

end

#print axioms V_eq_layercake
#print axioms V_asymp_quadratic
#print axioms halfLoad_quadratic_eval
#print axioms halfLoadTails_of_integerTails

end FossHalfLoad
