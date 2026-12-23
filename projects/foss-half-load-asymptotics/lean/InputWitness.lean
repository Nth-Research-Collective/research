import Challenge
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

/-- Canonical product sample space for the two-sided i.i.d. interarrival and service sequences. -/
abbrev WitnessSpace := (ℤ ⊕ ℤ) → ℝ

def coordA (i : ℤ) (ω : WitnessSpace) : ℝ := ω (Sum.inl i)

def coordB (i : ℤ) (ω : WitnessSpace) : ℝ := ω (Sum.inr i)

/-- Nondegenerate Uniform(0, 2) interarrival distribution with mean 1 and bounded support. -/
def uniformGapMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Ioc (0 : ℝ) 2))

/-- Scale parameter giving a Pareto(α) distribution exact mean `ρ` for `0 < ρ` and `1 < α`. -/
def paretoScale (ρ α : ℝ) : ℝ := ρ * (α - 1) / α

def witnessParetoDensity (a α x : ℝ) : ℝ := α * a ^ α * x ^ (-α - 1)

/-- Pareto distribution on `(a, ∞)` with survival function `(a / x)^α` for `x ≥ a`. -/
def witnessParetoMeasure (a α : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi a)).withDensity (fun x => ENNReal.ofReal (witnessParetoDensity a α x))

def witnessMarginal (ρ α : ℝ) : (ℤ ⊕ ℤ) → Measure ℝ :=
  Sum.elim (fun _ => uniformGapMeasure) (fun _ => witnessParetoMeasure (paretoScale ρ α) α)

def witnessMeasure (ρ α : ℝ) : Measure WitnessSpace :=
  Measure.infinitePi (witnessMarginal ρ α)

section UniformGap

lemma paretoScale_pos {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) : 0 < paretoScale ρ α := by
  unfold paretoScale
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  positivity

lemma uniformGapMeasure_apply (s : Set ℝ) :
    uniformGapMeasure s = (2 : ℝ≥0∞)⁻¹ * volume (s ∩ Set.Ioc (0 : ℝ) 2) := by
  simp [uniformGapMeasure, Measure.smul_apply, Measure.restrict_apply']

lemma isProbabilityMeasure_uniformGapMeasure : IsProbabilityMeasure uniformGapMeasure := by
  refine ⟨?_⟩
  rw [uniformGapMeasure_apply, Set.univ_inter, Real.volume_Ioc]
  norm_num [ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma uniformGapMeasure_nonneg : ∀ᵐ x ∂uniformGapMeasure, 0 ≤ x := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 2)), 0 ≤ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact le_of_lt hx.1
  exact Measure.ae_smul_measure h1 _

lemma integrable_id_uniformGapMeasure : Integrable (fun x : ℝ => x) uniformGapMeasure := by
  have hIoc : IntegrableOn (fun x : ℝ => x) (Set.Ioc (0 : ℝ) 2) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact hIoc.smul_measure (by simp)

lemma integral_id_uniformGapMeasure : ∫ x, x ∂uniformGapMeasure = 1 := by
  rw [uniformGapMeasure, integral_smul_measure]
  have h_eq : (∫ x in Set.Ioc (0 : ℝ) 2, x) = ∫ x in (0 : ℝ)..2, x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h_eq, integral_id]
  norm_num

lemma uniformGapMeasure_Ioi_of_le {x : ℝ} (hx : 2 ≤ x) :
    uniformGapMeasure (Set.Ioi x) = 0 := by
  rw [uniformGapMeasure_apply]
  have h_empty : Set.Ioi x ∩ Set.Ioc (0 : ℝ) 2 = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hyx hy0
    linarith
  rw [h_empty, measure_empty, mul_zero]

lemma uniformGapMeasure_Ioc_zero_one :
    uniformGapMeasure (Set.Ioc (0 : ℝ) 1) = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformGapMeasure_apply]
  have h_inter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc (0 : ℝ) 2 = Set.Ioc 0 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, and_iff_left_iff_imp]
    intro hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  rw [h_inter, Real.volume_Ioc]
  norm_num

lemma uniformGapMeasure_Ioc_one_two :
    uniformGapMeasure (Set.Ioc (1 : ℝ) 2) = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformGapMeasure_apply]
  have h_inter : Set.Ioc (1 : ℝ) 2 ∩ Set.Ioc (0 : ℝ) 2 = Set.Ioc 1 2 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, and_iff_left_iff_imp]
    intro hy
    exact ⟨by linarith [hy.1], hy.2⟩
  rw [h_inter, Real.volume_Ioc]
  norm_num

lemma uniformGapMeasure_not_ae_const (c : ℝ) : ¬ (∀ᵐ x ∂uniformGapMeasure, x = c) := by
  intro hc
  by_cases h1 : c ≤ 1
  · have hzero : uniformGapMeasure (Set.Ioc (1 : ℝ) 2) = 0 := by
      have hsub : Set.Ioc (1 : ℝ) 2 ⊆ {x : ℝ | x ≠ c} := by
        intro x hx
        exact ne_of_gt (lt_of_le_of_lt h1 hx.1)
      exact measure_mono_null hsub (by simpa [ae_iff] using hc)
    rw [uniformGapMeasure_Ioc_one_two] at hzero
    exact absurd hzero (by norm_num)
  · have hzero : uniformGapMeasure (Set.Ioc (0 : ℝ) 1) = 0 := by
      have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {x : ℝ | x ≠ c} := by
        intro x hx
        exact ne_of_lt (lt_of_le_of_lt hx.2 (not_le.mp h1))
      exact measure_mono_null hsub (by simpa [ae_iff] using hc)
    rw [uniformGapMeasure_Ioc_zero_one] at hzero
    exact absurd hzero (by norm_num)

end UniformGap

section ParetoService

lemma paretoDensity_nonneg {a α x : ℝ} (ha : 0 < a) (hα : 1 < α) (hx : 0 < x) :
    0 ≤ witnessParetoDensity a α x := by
  unfold witnessParetoDensity
  have hα0 : 0 < α := by linarith
  have h1 : 0 ≤ a ^ α := Real.rpow_nonneg (le_of_lt ha) _
  have h2 : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg (le_of_lt hx) _
  positivity

private lemma measurable_paretoDensity (a α : ℝ) : Measurable (witnessParetoDensity a α) := by
  unfold witnessParetoDensity
  fun_prop

lemma integral_paretoDensity_Ioi {a α x : ℝ} (ha : 0 < a) (hα : 1 < α) (hx : 0 < x) :
    ∫ t in Set.Ioi x, witnessParetoDensity a α t = a ^ α * x ^ (-α) := by
  unfold witnessParetoDensity
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx]
  have hα_ne : α ≠ 0 := by linarith
  have h_exp : -α - 1 + 1 = -α := by ring
  rw [h_exp]
  field_simp [hα_ne]

lemma paretoMeasure_Ioi_of_le {a α x : ℝ} (ha : 0 < a) (hα : 1 < α) (hax : a ≤ x) :
    witnessParetoMeasure a α (Set.Ioi x) = ENNReal.ofReal (a ^ α * x ^ (-α)) := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  rw [witnessParetoMeasure, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have h_inter : Set.Ioi x ∩ Set.Ioi a = Set.Ioi x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, and_iff_left_iff_imp]
    exact fun hy => lt_of_le_of_lt hax hy
  rw [h_inter]
  have hint : IntegrableOn (witnessParetoDensity a α) (Set.Ioi x) volume := by
    unfold witnessParetoDensity
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] witnessParetoDensity a α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact paretoDensity_nonneg ha hα (lt_trans hx ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_paretoDensity_Ioi ha hα hx]

lemma isProbabilityMeasure_paretoMeasure {a α : ℝ} (ha : 0 < a) (hα : 1 < α) :
    IsProbabilityMeasure (witnessParetoMeasure a α) := by
  refine ⟨?_⟩
  rw [witnessParetoMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (witnessParetoDensity a α) (Set.Ioi a) volume := by
    unfold witnessParetoDensity
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) ha).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] witnessParetoDensity a α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact paretoDensity_nonneg ha hα (lt_trans ha ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_paretoDensity_Ioi ha hα ha]
  have hprod : a ^ α * a ^ (-α) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  rw [hprod, ENNReal.ofReal_one]

lemma paretoMeasure_nonneg {a α : ℝ} (ha : 0 < a) : ∀ᵐ x ∂witnessParetoMeasure a α, 0 ≤ x := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Ioi a)), 0 ≤ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact le_of_lt (lt_trans ha hx)
  exact (ae_withDensity_iff (measurable_paretoDensity a α).ennreal_ofReal).2
    (h1.mono fun x hx _ => hx)

lemma paretoDensity_mul_id_eq {a α x : ℝ} (hx : 0 < x) :
    witnessParetoDensity a α x * x = α * a ^ α * x ^ (-α) := by
  unfold witnessParetoDensity
  calc
    α * a ^ α * x ^ (-α - 1) * x = α * a ^ α * (x ^ (-α - 1) * x ^ (1 : ℝ)) := by
      rw [Real.rpow_one]; ring
    _ = α * a ^ α * x ^ (-α - 1 + 1) := by rw [← Real.rpow_add hx]
    _ = α * a ^ α * x ^ (-α) := by ring_nf

lemma integrable_id_paretoMeasure {a α : ℝ} (ha : 0 < a) (hα : 1 < α) :
    Integrable (fun x : ℝ => x) (witnessParetoMeasure a α) := by
  rw [witnessParetoMeasure, integrable_withDensity_iff
    ((measurable_paretoDensity a α).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h_base : IntegrableOn (fun x : ℝ => α * a ^ α * x ^ (-α)) (Set.Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) ha).const_mul _
  refine h_base.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : 0 < x := lt_trans ha hx
  have hnn : 0 ≤ witnessParetoDensity a α x := paretoDensity_nonneg ha hα hx0
  simp only [ENNReal.toReal_ofReal hnn]
  rw [mul_comm x, paretoDensity_mul_id_eq hx0]

lemma integral_id_paretoMeasure {a α : ℝ} (ha : 0 < a) (hα : 1 < α) :
    ∫ x, x ∂witnessParetoMeasure a α = α * a / (α - 1) := by
  rw [witnessParetoMeasure, integral_withDensity_eq_integral_toReal_smul
    ((measurable_paretoDensity a α).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h_congr :
      (∫ x in Set.Ioi a, (ENNReal.ofReal (witnessParetoDensity a α x)).toReal • x) =
        ∫ x in Set.Ioi a, α * a ^ α * x ^ (-α) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := lt_trans ha hx
    have hnn : 0 ≤ witnessParetoDensity a α x := paretoDensity_nonneg ha hα hx0
    simp only [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    rw [paretoDensity_mul_id_eq hx0]
  rw [h_congr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) ha]
  have h_ne : α - 1 ≠ 0 := by linarith
  have h_pow : a ^ α * a ^ (-α + 1) = a := by
    rw [← Real.rpow_add ha]
    have : α + (-α + 1) = 1 := by ring
    rw [this, Real.rpow_one]
  calc
    α * a ^ α * (-a ^ (-α + 1) / (-α + 1))
        = -(α * (a ^ α * a ^ (-α + 1))) / (-(α - 1)) := by ring
    _ = -(α * a) / (-(α - 1)) := by rw [h_pow]
    _ = α * a / (α - 1) := by rw [neg_div_neg_eq]

lemma paretoMeasure_not_ae_const {a α : ℝ} (ha : 0 < a) (hα : 1 < α) (c : ℝ) :
    ¬ (∀ᵐ x ∂witnessParetoMeasure a α, x = c) := by
  intro hc
  let x₀ : ℝ := max a c + 1
  have hax : a ≤ x₀ := by linarith [le_max_left a c]
  have hcx : c < x₀ := by linarith [le_max_right a c]
  have hpos : 0 < witnessParetoMeasure a α (Set.Ioi x₀) := by
    rw [paretoMeasure_Ioi_of_le ha hα hax]
    have hx0 : 0 < x₀ := lt_of_lt_of_le ha hax
    have hrhs : 0 < a ^ α * x₀ ^ (-α) := by
      have h1 : 0 < a ^ α := Real.rpow_pos_of_pos ha _
      have h2 : 0 < x₀ ^ (-α) := Real.rpow_pos_of_pos hx0 _
      positivity
    exact ENNReal.ofReal_pos.2 hrhs
  have hzero : witnessParetoMeasure a α (Set.Ioi x₀) = 0 := by
    have hsub : Set.Ioi x₀ ⊆ {x : ℝ | x ≠ c} := by
      intro x hx
      exact ne_of_gt (lt_trans hcx hx)
    exact measure_mono_null hsub (by simpa [ae_iff] using hc)
  exact (ne_of_gt hpos) hzero

end ParetoService

section ProductWitness

lemma isProbabilityMeasure_witnessMarginal {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (j : ℤ ⊕ ℤ) : IsProbabilityMeasure (witnessMarginal ρ α j) := by
  cases j with
  | inl _ => exact isProbabilityMeasure_uniformGapMeasure
  | inr _ => exact isProbabilityMeasure_paretoMeasure (paretoScale_pos hρ hα) hα

lemma isProbabilityMeasure_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) :
    IsProbabilityMeasure (witnessMeasure ρ α) := by
  haveI : ∀ j, IsProbabilityMeasure (witnessMarginal ρ α j) :=
    isProbabilityMeasure_witnessMarginal hρ hα
  unfold witnessMeasure
  infer_instance

lemma map_coordA_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) (i : ℤ) :
    (witnessMeasure ρ α).map (coordA i) = uniformGapMeasure := by
  haveI : ∀ j, IsProbabilityMeasure (witnessMarginal ρ α j) :=
    isProbabilityMeasure_witnessMarginal hρ hα
  change (Measure.infinitePi (witnessMarginal ρ α)).map (fun ω : WitnessSpace => ω (Sum.inl i)) =
    witnessMarginal ρ α (Sum.inl i)
  exact Measure.infinitePi_map_eval (witnessMarginal ρ α) (Sum.inl i)

lemma map_coordB_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) (i : ℤ) :
    (witnessMeasure ρ α).map (coordB i) = witnessParetoMeasure (paretoScale ρ α) α := by
  haveI : ∀ j, IsProbabilityMeasure (witnessMarginal ρ α j) :=
    isProbabilityMeasure_witnessMarginal hρ hα
  change (Measure.infinitePi (witnessMarginal ρ α)).map (fun ω : WitnessSpace => ω (Sum.inr i)) =
    witnessMarginal ρ α (Sum.inr i)
  exact Measure.infinitePi_map_eval (witnessMarginal ρ α) (Sum.inr i)

lemma queueInput_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) :
    QueueInput (witnessMeasure ρ α) coordA coordB ρ := by
  haveI : ∀ j, IsProbabilityMeasure (witnessMarginal ρ α j) :=
    isProbabilityMeasure_witnessMarginal hρ hα
  have hmA : ∀ i, Measurable (coordA i) := fun i => measurable_pi_apply (Sum.inl i)
  have hmB : ∀ i, Measurable (coordB i) := fun i => measurable_pi_apply (Sum.inr i)
  have ha : 0 < paretoScale ρ α := paretoScale_pos hρ hα
  refine
    { measurableA := hmA
      measurableB := hmB
      nonnegativeA := fun i => by
        have hmap := map_coordA_witnessMeasure hρ hα i
        have h' : ∀ᵐ x ∂((witnessMeasure ρ α).map (coordA i)), 0 ≤ x := by
          rw [hmap]; exact uniformGapMeasure_nonneg
        exact (ae_map_iff (hmA i).aemeasurable measurableSet_Ici).1 h'
      nonnegativeB := fun i => by
        have hmap := map_coordB_witnessMeasure hρ hα i
        have h' : ∀ᵐ x ∂((witnessMeasure ρ α).map (coordB i)), 0 ≤ x := by
          rw [hmap]; exact paretoMeasure_nonneg ha
        exact (ae_map_iff (hmB i).aemeasurable measurableSet_Ici).1 h'
      sameA := fun i => by
        rw [map_coordA_witnessMeasure hρ hα i, map_coordA_witnessMeasure hρ hα 0]
      sameB := fun i => by
        rw [map_coordB_witnessMeasure hρ hα i, map_coordB_witnessMeasure hρ hα 0]
      independent := by
        have h_eq : (fun j : ℤ ⊕ ℤ => Sum.elim coordA coordB j) = (fun j ω => ω j) := by
          funext j ω
          cases j <;> rfl
        rw [h_eq]
        exact iIndepFun_infinitePi (P := witnessMarginal ρ α) (X := fun _ x => x) (by fun_prop)
      integrableA := by
        have h1 : Integrable (fun x : ℝ => x) ((witnessMeasure ρ α).map (coordA 0)) := by
          rw [map_coordA_witnessMeasure hρ hα 0]; exact integrable_id_uniformGapMeasure
        exact (integrable_map_measure h1.aestronglyMeasurable (hmA 0).aemeasurable).1 h1
      integrableB := by
        have h1 : Integrable (fun x : ℝ => x) ((witnessMeasure ρ α).map (coordB 0)) := by
          rw [map_coordB_witnessMeasure hρ hα 0]; exact integrable_id_paretoMeasure ha hα
        exact (integrable_map_measure h1.aestronglyMeasurable (hmB 0).aemeasurable).1 h1
      meanA := by
        have h := integral_map (μ := witnessMeasure ρ α) (hmA 0).aemeasurable
          (aestronglyMeasurable_id : AEStronglyMeasurable id _)
        dsimp only [id_eq] at h
        rw [map_coordA_witnessMeasure hρ hα 0, integral_id_uniformGapMeasure] at h
        exact h.symm
      meanB := by
        have h := integral_map (μ := witnessMeasure ρ α) (hmB 0).aemeasurable
          (aestronglyMeasurable_id : AEStronglyMeasurable id _)
        dsimp only [id_eq] at h
        rw [map_coordB_witnessMeasure hρ hα 0, integral_id_paretoMeasure ha hα] at h
        rw [← h]
        unfold paretoScale
        have hα0 : α ≠ 0 := by linarith
        have hα1 : α - 1 ≠ 0 := by linarith
        field_simp [hα0, hα1] }

lemma tail_coordB_witnessMeasure {ρ α x : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (hx : paretoScale ρ α ≤ x) :
    tail (witnessMeasure ρ α) (coordB 0) x = (paretoScale ρ α) ^ α * x ^ (-α) := by
  unfold tail
  have hmeas : Measurable (coordB 0) := measurable_pi_apply (Sum.inr 0)
  have hpre : {ω : WitnessSpace | x < coordB 0 ω} = coordB 0 ⁻¹' Set.Ioi x := rfl
  rw [hpre, ← Measure.map_apply hmeas measurableSet_Ioi, map_coordB_witnessMeasure hρ hα 0,
    paretoMeasure_Ioi_of_le (paretoScale_pos hρ hα) hα hx]
  have ha : 0 < paretoScale ρ α := paretoScale_pos hρ hα
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have hnn : 0 ≤ (paretoScale ρ α) ^ α * x ^ (-α) := by
    have h1 : 0 ≤ (paretoScale ρ α) ^ α := Real.rpow_nonneg (le_of_lt ha) _
    have h2 : 0 ≤ x ^ (-α) := Real.rpow_nonneg (le_of_lt hx0) _
    positivity
  exact ENNReal.toReal_ofReal hnn

lemma tail_coordA_witnessMeasure_of_le {ρ α x : ℝ} (hρ : 0 < ρ) (hα : 1 < α) (hx : 2 ≤ x) :
    tail (witnessMeasure ρ α) (coordA 0) x = 0 := by
  unfold tail
  have hmeas : Measurable (coordA 0) := measurable_pi_apply (Sum.inl 0)
  have hpre : {ω : WitnessSpace | x < coordA 0 ω} = coordA 0 ⁻¹' Set.Ioi x := rfl
  rw [hpre, ← Measure.map_apply hmeas measurableSet_Ioi, map_coordA_witnessMeasure hρ hα 0,
    uniformGapMeasure_Ioi_of_le hx, ENNReal.toReal_zero]

lemma regularServiceTail_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) :
    RegularServiceTail α (tail (witnessMeasure ρ α) (coordB 0)) := by
  refine ⟨fun _ => (paretoScale ρ α) ^ α, ?_, ?_⟩
  · refine ⟨Eventually.of_forall fun _ => Real.rpow_pos_of_pos (paretoScale_pos hρ hα) _, ?_⟩
    intro u _
    have hc : (paretoScale ρ α) ^ α ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (paretoScale_pos hρ hα) _)
    simp [div_self hc]
  · filter_upwards [eventually_ge_atTop (paretoScale ρ α)] with x hx
    rw [tail_coordB_witnessMeasure hρ hα hx, mul_comm]

lemma lightGapTail_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) :
    Tendsto (fun x => tail (witnessMeasure ρ α) (coordA 0) x /
      tail (witnessMeasure ρ α) (coordB 0) x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [tail_coordA_witnessMeasure_of_le hρ hα hx, zero_div]

lemma nondegenerateA_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) (c : ℝ) :
    ¬ (∀ᵐ ω ∂witnessMeasure ρ α, coordA 0 ω = c) := by
  intro hc
  have hmeas : Measurable (coordA 0) := measurable_pi_apply (Sum.inl 0)
  have hmap : ∀ᵐ x ∂((witnessMeasure ρ α).map (coordA 0)), x = c :=
    (ae_map_iff hmeas.aemeasurable (measurableSet_singleton c)).2 hc
  rw [map_coordA_witnessMeasure hρ hα 0] at hmap
  exact uniformGapMeasure_not_ae_const c hmap

lemma nondegenerateB_witnessMeasure {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 < α) (c : ℝ) :
    ¬ (∀ᵐ ω ∂witnessMeasure ρ α, coordB 0 ω = c) := by
  intro hc
  have hmeas : Measurable (coordB 0) := measurable_pi_apply (Sum.inr 0)
  have hmap : ∀ᵐ x ∂((witnessMeasure ρ α).map (coordB 0)), x = c :=
    (ae_map_iff hmeas.aemeasurable (measurableSet_singleton c)).2 hc
  rw [map_coordB_witnessMeasure hρ hα 0] at hmap
  exact paretoMeasure_not_ae_const (paretoScale_pos hρ hα) hα c hmap

end ProductWitness

section SideConditionsHalfLoad

/-- For the half-load Pareto-2 / Uniform(0,2) witness (`ρ = 1, α = 2`), the truncated net
    second moment `V` is strictly positive for every `x ≥ 2`. -/
lemma V_pos_halfLoad_alpha2 {x : ℝ} (hx : 2 ≤ x) :
    0 < V (witnessMeasure 1 2) (coordA 0) (coordB 0) 1 x := by
  have hρ : (0 : ℝ) < 1 := by norm_num
  have hα : (1 : ℝ) < 2 := by norm_num
  haveI : IsProbabilityMeasure (witnessMeasure 1 2) :=
    isProbabilityMeasure_witnessMeasure hρ hα
  unfold V
  let μ := witnessMeasure 1 2
  let net : WitnessSpace → ℝ := fun ω => coordB 0 ω - 1 * coordA 0 ω
  let E : Set WitnessSpace := {ω | |net ω| ≤ x}
  let G : Set WitnessSpace :=
    (coordA 0 ⁻¹' Set.Ioc (0 : ℝ) (1 / 2)) ∩ (coordB 0 ⁻¹' Set.Ioi (1 : ℝ) ∩ coordB 0 ⁻¹' Set.Iic (2 : ℝ))
  have hmA : Measurable (coordA 0) := measurable_pi_apply (Sum.inl 0)
  have hmB : Measurable (coordB 0) := measurable_pi_apply (Sum.inr 0)
  have hnet_meas : Measurable net := hmB.sub (measurable_const.mul hmA)
  have hE_meas : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp hnet_meas) measurable_const
  have hG_meas : MeasurableSet G :=
    (hmA measurableSet_Ioc).inter ((hmB measurableSet_Ioi).inter (hmB measurableSet_Iic))
  have hG_sub_E : G ⊆ E := by
    intro ω hω
    rcases hω with ⟨hA, hB1, hB2⟩
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic] at hA hB1 hB2
    show |coordB 0 ω - 1 * coordA 0 ω| ≤ x
    rw [one_mul, abs_of_pos (by linarith)]
    linarith
  have h_integrable : Integrable (Set.indicator E (fun ω => net ω ^ (2 : ℕ))) μ := by
    have hbd : ∀ ω, ‖Set.indicator E (fun ω => net ω ^ (2 : ℕ)) ω‖ ≤ x ^ (2 : ℕ) := by
      intro ω
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      · simp only [Set.indicator_of_notMem hω, norm_zero]
        positivity
    exact Integrable.of_bound
      ((hnet_meas.pow_const 2).indicator hE_meas).aestronglyMeasurable (x ^ (2 : ℕ))
      (ae_of_all _ hbd)
  have h_lower : (∫ ω, Set.indicator G (fun _ => (1 / 4 : ℝ)) ω ∂μ) ≤
      ∫ ω, Set.indicator E (fun ω => net ω ^ (2 : ℕ)) ω ∂μ := by
    refine integral_mono (integrable_const (1 / 4 : ℝ) |>.indicator hG_meas) h_integrable (fun ω => ?_)
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hG_sub_E hω)]
      rcases hω with ⟨hA, hB1, _⟩
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioi] at hA hB1
      have hdiff : (1 / 2 : ℝ) < net ω := by
        show (1 / 2 : ℝ) < coordB 0 ω - 1 * coordA 0 ω
        linarith
      nlinarith
    · rw [Set.indicator_of_notMem hω]
      by_cases hE : ω ∈ E
      · rw [Set.indicator_of_mem hE]; positivity
      · rw [Set.indicator_of_notMem hE]
  have h_indep : IndepFun (coordA 0) (coordB 0) μ := by
    have hind := (queueInput_witnessMeasure hρ hα).independent
    exact hind.indepFun (by simp : (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr 0)
  have hG_eq : G = coordA 0 ⁻¹' Set.Ioc (0 : ℝ) (1 / 2) ∩ coordB 0 ⁻¹' Set.Ioc (1 : ℝ) 2 := by
    ext ω
    simp [G, Set.Ioc, Set.Ioi, Set.Iic]
  have h_measG : μ G = uniformGapMeasure (Set.Ioc (0 : ℝ) (1 / 2)) *
      witnessParetoMeasure (paretoScale 1 2) 2 (Set.Ioc (1 : ℝ) 2) := by
    rw [hG_eq, h_indep.measure_inter_preimage_eq_mul _ _ measurableSet_Ioc measurableSet_Ioc,
      ← Measure.map_apply hmA measurableSet_Ioc, ← Measure.map_apply hmB measurableSet_Ioc,
      map_coordA_witnessMeasure hρ hα 0, map_coordB_witnessMeasure hρ hα 0]
  have hA_val : uniformGapMeasure (Set.Ioc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4) := by
    rw [uniformGapMeasure_apply]
    have h_inter : Set.Ioc (0 : ℝ) (1 / 2) ∩ Set.Ioc (0 : ℝ) 2 = Set.Ioc 0 (1 / 2) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, and_iff_left_iff_imp]
      intro hy; exact ⟨hy.1, by linarith [hy.2]⟩
    rw [h_inter, Real.volume_Ioc]
    norm_num [ENNReal.ofReal_div_of_pos]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hB_pos : 0 < witnessParetoMeasure (paretoScale 1 2) 2 (Set.Ioc (1 : ℝ) 2) := by
    have hscale : paretoScale 1 2 = 1 / 2 := by unfold paretoScale; norm_num
    rw [hscale]
    have h_diff : Set.Ioc (1 : ℝ) 2 = Set.Ioi (1 : ℝ) \ Set.Ioi (2 : ℝ) := by
      ext y; simp [Set.Ioc, Set.Ioi, not_lt]
    have h_sub : Set.Ioi (2 : ℝ) ⊆ Set.Ioi (1 : ℝ) :=
      fun y hy => lt_trans (by norm_num : (1 : ℝ) < 2) hy
    haveI : IsProbabilityMeasure (witnessParetoMeasure (1 / 2) 2) :=
      isProbabilityMeasure_paretoMeasure (by norm_num : (0 : ℝ) < 1 / 2) hα
    rw [h_diff, measure_sdiff h_sub measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _)]
    rw [paretoMeasure_Ioi_of_le (by norm_num) hα (by norm_num : (1 / 2 : ℝ) ≤ 1),
      paretoMeasure_Ioi_of_le (by norm_num) hα (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    have h1 : ((1 / 2 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (-(2 : ℝ))) = 1 / 4 := by norm_num
    have h2 : ((1 / 2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ))) = 1 / 16 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [h1, h2, ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  have hG_pos : 0 < μ.real G := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top μ G⟩
    rw [h_measG, hA_val]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne' hB_pos.ne'
  have h_lhs : ∫ ω, Set.indicator G (fun _ => (1 / 4 : ℝ)) ω ∂μ = (1 / 4 : ℝ) * μ.real G := by
    rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul, mul_comm]
  linarith [h_lower, h_lhs, show (0 : ℝ) < (1 / 4 : ℝ) * μ.real G by positivity]

/-- Upper bound `V(x) < x` for `x ≥ 40` on the half-load Pareto-2 / Uniform(0,2) witness,
    implying `x < T(x) = x^2 / V(x)`. -/
lemma V_lt_self_halfLoad_alpha2 {x : ℝ} (hx : 40 ≤ x) :
    V (witnessMeasure 1 2) (coordA 0) (coordB 0) 1 x < x := by
  have hρ : (0 : ℝ) < 1 := by norm_num
  have hα : (1 : ℝ) < 2 := by norm_num
  haveI : IsProbabilityMeasure (witnessMeasure 1 2) :=
    isProbabilityMeasure_witnessMeasure hρ hα
  unfold V
  let μ := witnessMeasure 1 2
  let net : WitnessSpace → ℝ := fun ω => coordB 0 ω - 1 * coordA 0 ω
  let E : Set WitnessSpace := {ω | |net ω| ≤ x}
  let Bcut : Set WitnessSpace := coordB 0 ⁻¹' Set.Iic (x + 2)
  have hmA : Measurable (coordA 0) := measurable_pi_apply (Sum.inl 0)
  have hmB : Measurable (coordB 0) := measurable_pi_apply (Sum.inr 0)
  have hnet_meas : Measurable net := hmB.sub (measurable_const.mul hmA)
  have hE_meas : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp hnet_meas) measurable_const
  have hBcut_meas : MeasurableSet Bcut := hmB measurableSet_Iic
  have hA_ae : ∀ᵐ ω ∂μ, coordA 0 ω ∈ Set.Ioc (0 : ℝ) 2 := by
    have h1 : ∀ᵐ y ∂uniformGapMeasure, y ∈ Set.Ioc (0 : ℝ) 2 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
    rw [← map_coordA_witnessMeasure hρ hα 0] at h1
    exact (ae_map_iff hmA.aemeasurable measurableSet_Ioc).1 h1
  have h_int_lhs : Integrable (Set.indicator E (fun ω => net ω ^ (2 : ℕ))) μ := by
    refine Integrable.of_bound
      ((hnet_meas.pow_const 2).indicator hE_meas).aestronglyMeasurable (x ^ (2 : ℕ))
      (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
  have h_int_B : Integrable (Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ))) μ := by
    have hB_ae : ∀ᵐ ω ∂μ, 0 ≤ coordB 0 ω := (queueInput_witnessMeasure hρ hα).nonnegativeB 0
    refine Integrable.of_bound
      (((hmB.pow_const 2).const_mul 2).indicator hBcut_meas).aestronglyMeasurable
      (2 * (x + 2) ^ (2 : ℕ)) ?_
    filter_upwards [hB_ae] with ω hω0
    by_cases hω : ω ∈ Bcut
    · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_pow, abs_of_nonneg hω0]
      have hle : coordB 0 ω ≤ x + 2 := hω
      nlinarith
    · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
  have h_step1 : (∫ ω, Set.indicator E (fun ω => net ω ^ (2 : ℕ)) ω ∂μ) ≤
      ∫ ω, (Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ)) ω + 8) ∂μ := by
    refine integral_mono_ae h_int_lhs (h_int_B.add (integrable_const 8)) ?_
    filter_upwards [hA_ae] with ω hA
    by_cases hE : ω ∈ E
    · rw [Set.indicator_of_mem hE]
      have hB_le : coordB 0 ω ≤ x + 2 := by
        have h1 : coordB 0 ω - 1 * coordA 0 ω ≤ x := (abs_le.1 hE).2
        linarith [hA.2]
      have hBmem : ω ∈ Bcut := hB_le
      rw [Set.indicator_of_mem hBmem]
      have hnet_eq : net ω = coordB 0 ω - coordA 0 ω := by simp [net]
      rw [hnet_eq]
      have hA_sq : coordA 0 ω ^ (2 : ℕ) ≤ 4 := by nlinarith [hA.1, hA.2]
      nlinarith [sq_nonneg (coordB 0 ω + coordA 0 ω)]
    · rw [Set.indicator_of_notMem hE]
      have hnn : 0 ≤ Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ)) ω := by
        by_cases hBmem : ω ∈ Bcut
        · rw [Set.indicator_of_mem hBmem]; positivity
        · rw [Set.indicator_of_notMem hBmem]
      linarith
  have h_split :
      (∫ ω, (Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ)) ω + 8) ∂μ) =
        (∫ ω, Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ)) ω ∂μ) + 8 := by
    rw [integral_add h_int_B (integrable_const 8), integral_const, probReal_univ,
      one_smul]
  have h_B_push :
      (∫ ω, Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ)) ω ∂μ) =
        ∫ b in Set.Ioc (1 / 2 : ℝ) (x + 2), (b ^ (-1 : ℝ)) := by
    have h_comp :
        Set.indicator Bcut (fun ω => 2 * coordB 0 ω ^ (2 : ℕ)) =
          (fun b => Set.indicator (Set.Iic (x + 2)) (fun b => 2 * b ^ (2 : ℕ)) b) ∘ coordB 0 := by
      funext ω
      by_cases h : coordB 0 ω ≤ x + 2 <;> simp [Bcut, h]
    rw [h_comp]
    dsimp only [Function.comp_apply]
    have hf_meas : Measurable (Set.indicator (Set.Iic (x + 2)) (fun b : ℝ => 2 * b ^ (2 : ℕ))) :=
      ((measurable_id.pow_const 2).const_mul 2).indicator measurableSet_Iic
    rw [← integral_map hmB.aemeasurable hf_meas.aestronglyMeasurable,
      map_coordB_witnessMeasure hρ hα 0]
    have hscale : paretoScale 1 2 = 1 / 2 := by unfold paretoScale; norm_num
    rw [hscale, witnessParetoMeasure, integral_withDensity_eq_integral_toReal_smul
      ((measurable_paretoDensity (1 / 2) 2).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards with b
    by_cases h1 : b ∈ Set.Ioi (1 / 2 : ℝ)
    · by_cases h2 : b ∈ Set.Iic (x + 2)
      · have hIoc : b ∈ Set.Ioc (1 / 2 : ℝ) (x + 2) := ⟨h1, h2⟩
        simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hIoc,
          smul_eq_mul]
        have hb0 : 0 < b := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h1
        have hnn : 0 ≤ witnessParetoDensity (1 / 2) 2 b :=
          paretoDensity_nonneg (by norm_num) hα hb0
        rw [ENNReal.toReal_ofReal hnn]
        unfold witnessParetoDensity
        have h_half : (2 : ℝ) * (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 2 := by norm_num
        rw [h_half]
        have hpow : b ^ (-(2 : ℝ) - 1) * b ^ (2 : ℕ) = b ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast b 2, ← Real.rpow_add hb0]
          norm_num
        calc
          1 / 2 * b ^ (-(2 : ℝ) - 1) * (2 * b ^ (2 : ℕ))
              = b ^ (-(2 : ℝ) - 1) * b ^ (2 : ℕ) := by ring
          _ = b ^ (-1 : ℝ) := hpow
      · have hIoc : b ∉ Set.Ioc (1 / 2 : ℝ) (x + 2) := fun h => h2 h.2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hIoc,
          smul_zero]
    · have hIoc : b ∉ Set.Ioc (1 / 2 : ℝ) (x + 2) := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hIoc]
  have h_B_bound : (∫ b in Set.Ioc (1 / 2 : ℝ) (x + 2), (b ^ (-1 : ℝ))) ≤
      4 * Real.sqrt (x + 2) := by
    have h_le_interval : (1 / 2 : ℝ) ≤ x + 2 := by linarith
    have h_cont1 : ContinuousOn (fun b : ℝ => b ^ (-1 : ℝ)) (Set.Icc (1 / 2 : ℝ) (x + 2)) :=
      ContinuousOn.rpow_const continuousOn_id (fun b hb => Or.inl (ne_of_gt (by show (0 : ℝ) < b; linarith [hb.1])))
    have h_cont2 : ContinuousOn (fun b : ℝ => (2 : ℝ) * b ^ (-(1 / 2 : ℝ)))
        (Set.Icc (1 / 2 : ℝ) (x + 2)) :=
      (ContinuousOn.rpow_const continuousOn_id (fun b hb => Or.inl (ne_of_gt (by show (0 : ℝ) < b; linarith [hb.1])))).const_mul 2
    have h_mono :
        (∫ b in Set.Ioc (1 / 2 : ℝ) (x + 2), (b ^ (-1 : ℝ))) ≤
          ∫ b in Set.Ioc (1 / 2 : ℝ) (x + 2), (2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := by
      refine setIntegral_mono_on (h_cont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (h_cont2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc (fun b hb => ?_)
      have hb0 : 0 < b := by linarith [hb.1]
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt b := by
        have hsq : ((1 / 2 : ℝ) ^ (2 : ℕ)) ≤ b := by linarith [hb.1]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
      have h_b1 : b ^ (-1 : ℝ) = b⁻¹ := by rw [Real.rpow_neg_one]
      have h_b2 : b ^ (-(1 / 2 : ℝ)) = (Real.sqrt b)⁻¹ := by
        rw [Real.rpow_neg (le_of_lt hb0), ← Real.sqrt_eq_rpow]
      rw [h_b1, h_b2]
      have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
      have hsq_eq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (le_of_lt hb0)
      have : (2 : ℝ) * (Real.sqrt b)⁻¹ - b⁻¹ = (2 * Real.sqrt b - 1) / b := by
        field_simp [hb0.ne', hsb_pos.ne']
        nlinarith [hsq_eq]
      have hnum : 0 ≤ 2 * Real.sqrt b - 1 := by linarith
      have hdiv : 0 ≤ (2 * Real.sqrt b - 1) / b := div_nonneg hnum (le_of_lt hb0)
      linarith
    have h_eval :
        (∫ b in Set.Ioc (1 / 2 : ℝ) (x + 2), (2 : ℝ) * b ^ (-(1 / 2 : ℝ))) =
          4 * Real.sqrt (x + 2) - 4 * Real.sqrt (1 / 2) := by
      rw [← intervalIntegral.integral_of_le h_le_interval, intervalIntegral.integral_const_mul]
      have h_int : ∫ b in (1 / 2 : ℝ)..(x + 2), b ^ (-(1 / 2 : ℝ)) =
          ((x + 2) ^ (-(1 / 2 : ℝ) + 1) - (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) + 1)) /
            (-(1 / 2 : ℝ) + 1) := by
        refine integral_rpow (Or.inl (by norm_num))
      rw [h_int]
      have h_half : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h_half, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring
    have hsqrt_nn : 0 ≤ 4 * Real.sqrt (1 / 2) := by positivity
    linarith [h_mono, h_eval]
  have h_final : 4 * Real.sqrt (x + 2) + 8 < x := by
    have hsq_lt : (4 * Real.sqrt (x + 2)) ^ (2 : ℕ) < (x - 8) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x + 2)]
      nlinarith
    have h_nonneg1 : 0 ≤ 4 * Real.sqrt (x + 2) := by positivity
    have h_nonneg2 : 0 ≤ x - 8 := by linarith
    nlinarith
  linarith [h_step1, h_split, h_B_push, h_B_bound, h_final]

end SideConditionsHalfLoad

section ChallengeWitnesses

/-- Concrete nondegenerate witness for the half-load `s = 2, k = 1, α = 2` regime of
    `Challenge.frozen`, using Uniform(0, 2) gaps and Pareto(2, 1/2) services. -/
theorem halfLoad_alpha2_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B : ℤ → Ω → ℝ),
      let s : ℕ := 2
      let k : ℕ := 1
      let ρ : ℝ := 1
      let α : ℝ := 2
      let F := tail μ (B 0)
      let variance := V μ (A 0) (B 0) k
      let time := T α F variance
      0 < ρ ∧ ρ < (s : ℝ) ∧ 1 < α ∧ ρ = (k : ℝ) ∧
      QueueInput μ A B ρ ∧
      RegularServiceTail α F ∧
      Tendsto (fun x => tail μ (A 0) x / F x) atTop (𝓝 0) ∧
      equivTail F (fun x => (1 / 4 : ℝ) * x ^ (-2 : ℝ)) ∧
      (∀ c : ℝ, ¬ (∀ᵐ ω ∂μ, A 0 ω = c)) ∧
      (∀ c : ℝ, ¬ (∀ᵐ ω ∂μ, B 0 ω = c)) ∧
      (∀ᶠ x in atTop, F x > 0 ∧ variance x > 0 ∧ x < time x) := by
  have hρ : (0 : ℝ) < 1 := by norm_num
  have hα : (1 : ℝ) < 2 := by norm_num
  refine ⟨WitnessSpace, inferInstance, witnessMeasure 1 2,
    isProbabilityMeasure_witnessMeasure hρ hα, coordA, coordB, ?_⟩
  dsimp only
  have hscale : paretoScale 1 2 = 1 / 2 := by unfold paretoScale; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    queueInput_witnessMeasure hρ hα,
    regularServiceTail_witnessMeasure hρ hα,
    lightGapTail_witnessMeasure hρ hα, ?_,
    nondegenerateA_witnessMeasure hρ hα,
    nondegenerateB_witnessMeasure hρ hα, ?_⟩
  · refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hpow : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos hx _
      positivity
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_scale : paretoScale 1 2 ≤ x := by linarith
      rw [tail_coordB_witnessMeasure hρ hα hx_scale, hscale]
      have h_pow : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
      rw [h_pow]
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) * x ^ (-2 : ℝ) := by
        have hp : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        positivity
      exact (div_self hpos.ne').symm
  · filter_upwards [eventually_ge_atTop (40 : ℝ)] with x hx
    have hx_scale : paretoScale 1 2 ≤ x := by linarith
    have hF : 0 < tail (witnessMeasure 1 2) (coordB 0) x := by
      rw [tail_coordB_witnessMeasure hρ hα hx_scale, hscale]
      have h1 : 0 < (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      have h2 : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    have hV_pos : 0 < V (witnessMeasure 1 2) (coordA 0) (coordB 0) 1 x :=
      V_pos_halfLoad_alpha2 (by linarith)
    have hV_lt : V (witnessMeasure 1 2) (coordA 0) (coordB 0) 1 x < x :=
      V_lt_self_halfLoad_alpha2 hx
    have hT : x < T 2 (tail (witnessMeasure 1 2) (coordB 0))
        (V (witnessMeasure 1 2) (coordA 0) (coordB 0) 1) x := by
      unfold T
      rw [if_neg (by norm_num : ¬ ((2 : ℝ) < 2))]
      rw [lt_div_iff₀ hV_pos]
      nlinarith
    exact ⟨hF, by simpa using hV_pos, by simpa using hT⟩

/-- Concrete nondegenerate witness for the stable half-load `s = 2, k = 1, α = 3/2` regime. -/
theorem halfLoad_alpha32_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B : ℤ → Ω → ℝ),
      let s : ℕ := 2
      let k : ℕ := 1
      let ρ : ℝ := 1
      let α : ℝ := 3 / 2
      let F := tail μ (B 0)
      let variance := V μ (A 0) (B 0) k
      let time := T α F variance
      0 < ρ ∧ ρ < (s : ℝ) ∧ 1 < α ∧ α < 2 ∧ ρ = (k : ℝ) ∧
      QueueInput μ A B ρ ∧
      RegularServiceTail α F ∧
      Tendsto (fun x => tail μ (A 0) x / F x) atTop (𝓝 0) ∧
      (∀ c : ℝ, ¬ (∀ᵐ ω ∂μ, A 0 ω = c)) ∧
      (∀ c : ℝ, ¬ (∀ᵐ ω ∂μ, B 0 ω = c)) ∧
      (∀ᶠ x in atTop, F x > 0 ∧ x < time x) := by
  have hρ : (0 : ℝ) < 1 := by norm_num
  have hα : (1 : ℝ) < 3 / 2 := by norm_num
  refine ⟨WitnessSpace, inferInstance, witnessMeasure 1 (3 / 2),
    isProbabilityMeasure_witnessMeasure hρ hα, coordA, coordB, ?_⟩
  dsimp only
  have hscale : paretoScale 1 (3 / 2) = 1 / 3 := by unfold paretoScale; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    queueInput_witnessMeasure hρ hα,
    regularServiceTail_witnessMeasure hρ hα,
    lightGapTail_witnessMeasure hρ hα,
    nondegenerateA_witnessMeasure hρ hα,
    nondegenerateB_witnessMeasure hρ hα, ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with x hx
  have hx_scale : paretoScale 1 (3 / 2) ≤ x := by linarith
  have hF_eq : tail (witnessMeasure 1 (3 / 2)) (coordB 0) x =
      (1 / 3 : ℝ) ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
    rw [tail_coordB_witnessMeasure hρ hα hx_scale, hscale]
  have hF_pos : 0 < tail (witnessMeasure 1 (3 / 2)) (coordB 0) x := by
    rw [hF_eq]
    have h1 : 0 < (1 / 3 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hT : x < T (3 / 2) (tail (witnessMeasure 1 (3 / 2)) (coordB 0))
      (V (witnessMeasure 1 (3 / 2)) (coordA 0) (coordB 0) 1) x := by
    unfold T
    rw [if_pos (by norm_num : (3 / 2 : ℝ) < 2), lt_div_iff₀ hF_pos, hF_eq]
    have hx0 : 0 < x := by linarith
    have h_mul : x * ((1 / 3 : ℝ) ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) =
        (1 / 3 : ℝ) ^ (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
      have h1 : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
        calc
          x * x ^ (-(3 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by rw [← Real.rpow_add hx0]
          _ = x ^ (-(1 / 2 : ℝ)) := by norm_num
      rw [mul_left_comm, h1]
    rw [h_mul]
    have h_a_le : (1 / 3 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h_x_lt : x ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (le_of_lt hx0)]
      have hgt : 1 < x ^ (1 / 2 : ℝ) :=
        Real.one_lt_rpow (by linarith : (1 : ℝ) < x) (by norm_num)
      exact inv_lt_one_of_one_lt₀ hgt
    have h_x_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hx0) _
    nlinarith
  exact ⟨hF_pos, by simpa using hT⟩

/-- Concrete nondegenerate witness for the noninteger-load regime `s = 2, ρ = 3/2, α = 2`. -/
theorem noninteger_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B : ℤ → Ω → ℝ),
      let s : ℕ := 2
      let ρ : ℝ := 3 / 2
      let α : ℝ := 2
      let F := tail μ (B 0)
      0 < ρ ∧ ρ < (s : ℝ) ∧ 1 < α ∧ ρ ≠ (⌊ρ⌋₊ : ℝ) ∧
      QueueInput μ A B ρ ∧
      RegularServiceTail α F ∧
      (∀ c : ℝ, ¬ (∀ᵐ ω ∂μ, A 0 ω = c)) ∧
      (∀ c : ℝ, ¬ (∀ᵐ ω ∂μ, B 0 ω = c)) := by
  have hρ : (0 : ℝ) < 3 / 2 := by norm_num
  have hα : (1 : ℝ) < 2 := by norm_num
  refine ⟨WitnessSpace, inferInstance, witnessMeasure (3 / 2) 2,
    isProbabilityMeasure_witnessMeasure hρ hα, coordA, coordB, ?_⟩
  dsimp only
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hfloor]; norm_num,
    queueInput_witnessMeasure hρ hα,
    regularServiceTail_witnessMeasure hρ hα,
    nondegenerateA_witnessMeasure hρ hα,
    nondegenerateB_witnessMeasure hρ hα⟩

/-- Negative control: a degenerate zero-service law cannot satisfy `RegularServiceTail`. -/
theorem dirac_zero_not_regularServiceTail (α : ℝ) :
    ¬ RegularServiceTail α (tail (Measure.dirac (0 : ℝ)) id) := by
  rintro ⟨ℓ, ⟨hℓ_pos, _⟩, hF_eq⟩
  have h_ev : ∀ᶠ x in atTop, 0 < x ∧ 0 < ℓ x ∧ tail (Measure.dirac (0 : ℝ)) id x = x ^ (-α) * ℓ x :=
    (eventually_gt_atTop (0 : ℝ)).and (hℓ_pos.and hF_eq)
  rcases h_ev.exists with ⟨x, hx0, hℓx, hEq⟩
  have htail_zero : tail (Measure.dirac (0 : ℝ)) id x = 0 := by
    unfold tail
    have hset : {ω : ℝ | x < id ω} = Set.Ioi x := rfl
    have hnot : (0 : ℝ) ∉ Set.Ioi x := by simp [not_lt.2 (le_of_lt hx0)]
    rw [hset, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem hnot,
      ENNReal.toReal_zero]
  have hrhs_pos : 0 < x ^ (-α) * ℓ x :=
    mul_pos (Real.rpow_pos_of_pos hx0 _) hℓx
  linarith

end ChallengeWitnesses

end

#print axioms halfLoad_alpha2_witness
#print axioms halfLoad_alpha32_witness
#print axioms noninteger_witness
#print axioms dirac_zero_not_regularServiceTail

end FossHalfLoad
