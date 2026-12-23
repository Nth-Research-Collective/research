import PrescribedMarks
import FluidCoeffProps
import EnvelopeProb
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Prescribed-Marks Integration Limit (`paper/bounded.tex`, Subsection 3.1)

Proves the Pareto product measure formula on boxes and the general dyadic-grid
integration limit for `j ≥ 1` prescribed marks above threshold `δ' * (x + n)`
intersected with any measurable test set `G ⊆ MarkVector j` having null frontier.
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section ParetoMeasure

/-- Product Pareto density `∏ i, α * z_i ^ (-α - 1)` on `MarkVector j = Fin j → ℝ × ℝ`. -/
def paretoDensity (α : ℝ) {j : ℕ} (v : MarkVector j) : ℝ≥0∞ :=
  ∏ i : Fin j, ENNReal.ofReal (α * (v i).2 ^ (-α - 1))

/-- Product Lebesgue × Pareto measure on `MarkVector j = Fin j → ℝ × ℝ`. -/
def paretoMeasure (α : ℝ) (j : ℕ) : Measure (MarkVector j) :=
  (volume : Measure (MarkVector j)).withDensity (paretoDensity α)

lemma measurable_paretoDensity (α : ℝ) (j : ℕ) :
    Measurable (paretoDensity α (j := j)) := by
  unfold paretoDensity
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact (measurable_snd.comp (measurable_pi_apply i)).pow_const (-α - 1)

lemma fluidCoefficient_eq_paretoMeasure (s : ℕ) (ρ α : ℝ) (j : ℕ)
    (hs : 1 ≤ s) (hρ : 0 < ρ) :
    fluidCoefficient s ρ α j =
      paretoMeasure α j {v | admissibleMarks v ∧ 1 < fluidDelay s ρ v} := by
  unfold fluidCoefficient paretoMeasure paretoDensity
  have hmeas : MeasurableSet {v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v} :=
    (isOpen_admissible_fluidDelay_gt_one hs hρ).measurableSet
  rw [withDensity_apply _ hmeas, ← lintegral_indicator hmeas]

lemma paretoMeasure_eq_zero_of_volume_zero (α : ℝ) {j : ℕ} {E : Set (MarkVector j)}
    (hE : (volume : Measure (MarkVector j)) E = 0) :
    paretoMeasure α j E = 0 :=
  withDensity_absolutelyContinuous (volume : Measure (MarkVector j)) (paretoDensity α) hE

/-- Product factorization of `paretoMeasure α j` on rectangular sets `Set.univ.pi S`. -/
lemma paretoMeasure_univ_pi (α : ℝ) :
    ∀ {j : ℕ} (S : Fin j → Set (ℝ × ℝ)), (∀ i, MeasurableSet (S i)) →
      paretoMeasure α j (Set.univ.pi S) =
        ∏ i : Fin j, ∫⁻ p in S i, ENNReal.ofReal (α * p.2 ^ (-α - 1)) ∂(volume : Measure (ℝ × ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro S _
    unfold paretoMeasure paretoDensity
    rw [withDensity_apply _ (MeasurableSet.univ_pi fun i => i.elim0)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact Measure.pi_pi _ _ |>.trans (by simp)
  | succ j ih =>
    intro S hS
    unfold paretoMeasure
    have hmeas : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
    rw [withDensity_apply _ hmeas, ← lintegral_indicator hmeas]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) (0 : Fin (j + 1))
    have hmp : MeasurePreserving e (volume : Measure (MarkVector (j + 1)))
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (MarkVector j))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) 0
    have hsymm := hmp.symm
    have hlint := hsymm.lintegral_comp
      ((measurable_paretoDensity α (j + 1)).indicator hmeas)
    rw [← hlint]
    rw [lintegral_prod]
    swap
    · exact (((measurable_paretoDensity α (j + 1)).indicator hmeas).comp e.symm.measurable).aemeasurable
    have hrewrite : ∀ (p : ℝ × ℝ) (u : MarkVector j),
        (Set.univ.pi S).indicator (paretoDensity α) (e.symm (p, u)) =
          ((S 0).indicator (fun q : ℝ × ℝ => ENNReal.ofReal (α * q.2 ^ (-α - 1))) p) *
            ((Set.univ.pi (fun i : Fin j => S i.succ)).indicator (paretoDensity α) u) := by
      intro p u
      have hmem : e.symm (p, u) ∈ Set.univ.pi S ↔ p ∈ S 0 ∧ u ∈ Set.univ.pi (fun i : Fin j => S i.succ) := by
        simp only [Set.mem_univ_pi, Fin.forall_fin_succ]
        have h0 : e.symm (p, u) 0 = p := by simp [e]
        have hsucc : ∀ i : Fin j, e.symm (p, u) i.succ = u i := fun i => by simp [e]
        simp only [h0, hsucc]
      by_cases hp : p ∈ S 0
      · by_cases hu : u ∈ Set.univ.pi (fun i : Fin j => S i.succ)
        · rw [Set.indicator_of_mem (hmem.mpr ⟨hp, hu⟩), Set.indicator_of_mem hp, Set.indicator_of_mem hu]
          unfold paretoDensity
          rw [Fin.prod_univ_succ]
          have h0 : e.symm (p, u) 0 = p := by simp [e]
          have hsucc : ∀ i : Fin j, e.symm (p, u) i.succ = u i := fun i => by simp [e]
          simp only [h0, hsucc]
        · rw [Set.indicator_of_notMem (fun h => hu (hmem.mp h).2), Set.indicator_of_notMem hu, mul_zero]
      · rw [Set.indicator_of_notMem (fun h => hp (hmem.mp h).1), Set.indicator_of_notMem hp, zero_mul]
    simp_rw [hrewrite, lintegral_const_mul _ ((measurable_paretoDensity α j).indicator (MeasurableSet.univ_pi fun i => hS i.succ))]
    have hm0 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (α * q.2 ^ (-α - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const (-α - 1)))
    rw [lintegral_mul_const _ (hm0.indicator (hS 0))]
    rw [lintegral_indicator (hS 0)]
    have hS_succ : MeasurableSet (Set.univ.pi fun i : Fin j => S i.succ) :=
      MeasurableSet.univ_pi fun i => hS i.succ
    rw [lintegral_indicator hS_succ]
    have hih := ih (fun i : Fin j => S i.succ) (fun i => hS i.succ)
    unfold paretoMeasure at hih
    rw [withDensity_apply _ hS_succ] at hih
    rw [hih, Fin.prod_univ_succ]

/-- 1D Pareto integral on `Set.Ioc z₀ z₁` for `0 < z₀ ≤ z₁` and `α > 0`. -/
lemma lintegral_pareto_Ioc {α z₀ z₁ : ℝ} (hα : 0 < α) (hz₀ : 0 < z₀) (hz : z₀ ≤ z₁) :
    ∫⁻ z in Set.Ioc z₀ z₁, ENNReal.ofReal (α * z ^ (-α - 1)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (z₀ ^ (-α) - z₁ ^ (-α)) := by
  have hcont : ContinuousOn (fun z : ℝ => α * z ^ (-α - 1)) (Set.Icc z₀ z₁) := by
    refine continuousOn_const.mul ?_
    intro z hz_mem
    have hz_pos : z ≠ 0 := (hz₀.trans_le hz_mem.1).ne'
    exact (Real.continuousAt_rpow_const z (-α - 1) (Or.inl hz_pos)).continuousWithinAt
  have hint_iv : IntervalIntegrable (fun z : ℝ => α * z ^ (-α - 1)) volume z₀ z₁ :=
    hcont.intervalIntegrable_of_Icc hz
  have hint : IntegrableOn (fun z : ℝ => α * z ^ (-α - 1)) (Set.Ioc z₀ z₁) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mp hint_iv
  have hnn : ∀ᵐ z ∂(volume.restrict (Set.Ioc z₀ z₁)), 0 ≤ α * z ^ (-α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz_mem
    exact mul_nonneg hα.le (Real.rpow_nonneg (hz₀.trans hz_mem.1).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [← intervalIntegral.integral_of_le hz, intervalIntegral.integral_const_mul]
  have hnot0 : (0 : ℝ) ∉ Set.uIcc z₀ z₁ := by
    rw [Set.uIcc_of_le hz]; intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩)]
  have hring : α * ((z₁ ^ (-α - 1 + 1) - z₀ ^ (-α - 1 + 1)) / (-α - 1 + 1)) =
      z₀ ^ (-α) - z₁ ^ (-α) := by
    have hne : -α ≠ 0 := by linarith
    have hexp : -α - 1 + 1 = -α := by ring
    rw [hexp]
    field_simp [hne]
    ring
  rw [hring]

/-- 1D Pareto integral on `Set.Ioi z₀` for `0 < z₀` and `α > 0`. -/
lemma lintegral_pareto_Ioi {α z₀ : ℝ} (hα : 0 < α) (hz₀ : 0 < z₀) :
    ∫⁻ z in Set.Ioi z₀, ENNReal.ofReal (α * z ^ (-α - 1)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (z₀ ^ (-α)) := by
  have hunion : Set.Ioi z₀ = ⋃ n : ℕ, Set.Ioc z₀ (z₀ + (n : ℝ)) := by
    ext z; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge (z - z₀)
      exact ⟨n, hz, by linarith⟩
    · rintro ⟨_, h1, _⟩; exact h1
  have hmono : Monotone (fun n : ℕ => Set.Ioc z₀ (z₀ + (n : ℝ))) := fun m n hmn =>
    Set.Ioc_subset_Ioc_right (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  rw [hunion, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
  have hind_iSup : ∀ z : ℝ,
      (⋃ n : ℕ, Set.Ioc z₀ (z₀ + (n : ℝ))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1))) z =
        ⨆ n : ℕ, (Set.Ioc z₀ (z₀ + (n : ℝ))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1))) z := by
    intro z
    by_cases hz : z ∈ ⋃ n : ℕ, Set.Ioc z₀ (z₀ + (n : ℝ))
    · rw [Set.indicator_of_mem hz]
      rcases Set.mem_iUnion.mp hz with ⟨n₀, hn₀⟩
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ z)
      calc ENNReal.ofReal (α * z ^ (-α - 1))
          = (Set.Ioc z₀ (z₀ + (n₀ : ℝ))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1))) z :=
            (Set.indicator_of_mem hn₀ (fun z => ENNReal.ofReal (α * z ^ (-α - 1)))).symm
        _ ≤ _ := le_iSup (fun n : ℕ => (Set.Ioc z₀ (z₀ + (n : ℝ))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1))) z) n₀
    · rw [Set.indicator_of_notMem hz]
      symm; refine iSup_eq_bot.mpr fun n => ?_
      rw [Set.indicator_of_notMem (fun hn => hz (Set.mem_iUnion.mpr ⟨n, hn⟩))]; rfl
  let g : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ioc z₀ (z₀ + (n : ℝ))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1)))
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-α - 1)))).indicator measurableSet_Ioc
  have hg_mono : Monotone g := fun m n hmn z =>
    Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) z
  have hfun_eq : (⋃ n : ℕ, Set.Ioc z₀ (z₀ + (n : ℝ))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1))) =
      fun z => ⨆ n : ℕ, g n z := funext hind_iSup
  rw [hfun_eq, lintegral_iSup hg_meas hg_mono]
  simp_rw [g, lintegral_indicator measurableSet_Ioc]
  have heq : ∀ n : ℕ, ∫⁻ z in Set.Ioc z₀ (z₀ + (n : ℝ)), ENNReal.ofReal (α * z ^ (-α - 1)) ∂volume =
      ENNReal.ofReal (z₀ ^ (-α) - (z₀ + (n : ℝ)) ^ (-α)) := fun n =>
    lintegral_pareto_Ioc hα hz₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp_rw [heq]
  have htend_real : Tendsto (fun n : ℕ => z₀ ^ (-α) - (z₀ + (n : ℝ)) ^ (-α)) atTop (𝓝 (z₀ ^ (-α))) := by
    have h1 : Tendsto (fun n : ℕ => (z₀ + (n : ℝ)) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h1
  have htend_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (z₀ ^ (-α) - (z₀ + (n : ℝ)) ^ (-α)))
      atTop (𝓝 (ENNReal.ofReal (z₀ ^ (-α)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  have hmono_val : Monotone (fun n : ℕ => ENNReal.ofReal (z₀ ^ (-α) - (z₀ + (n : ℝ)) ^ (-α))) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    have hle : z₀ + (m : ℝ) ≤ z₀ + (n : ℝ) := by linarith [Nat.cast_le (α := ℝ).mpr hmn]
    have hpos : 0 < z₀ + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hrpow := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -α ≤ 0)
    linarith
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend_enn

/-- Exact Pareto measure of a coordinate box `Set.univ.pi (fun i => Ioc a₀ a₁ ×ˢ Ioc z₀ z₁)`. -/
lemma paretoMeasure_box_eq {α : ℝ} (hα : 0 < α) {j : ℕ}
    (a₀ a₁ z₀ z₁ : Fin j → ℝ) (ha : ∀ i, a₀ i ≤ a₁ i)
    (hz₀ : ∀ i, 0 < z₀ i) (hz : ∀ i, z₀ i ≤ z₁ i) :
    paretoMeasure α j (Set.univ.pi fun i => Set.Ioc (a₀ i) (a₁ i) ×ˢ Set.Ioc (z₀ i) (z₁ i)) =
      ∏ i : Fin j, ENNReal.ofReal ((a₁ i - a₀ i) * ((z₀ i) ^ (-α) - (z₁ i) ^ (-α))) := by
  rw [paretoMeasure_univ_pi α _ fun i => measurableSet_Ioc.prod measurableSet_Ioc]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  swap
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const (-α - 1)))).aemeasurable
  simp_rw [lintegral_pareto_Ioc hα (hz₀ i) (hz i)]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr (ha i))]

/-- Exact finite Pareto measure of `{v : MarkVector j | ∀ i, 0 < (v i).1 ∧ δ' * (1 + (v i).1) < (v i).2}`. -/
lemma paretoMeasure_above_threshold_lt_top {α δ' : ℝ} (hα : 1 < α) (hδ' : 0 < δ') (j : ℕ) :
    paretoMeasure α j {v | ∀ i : Fin j, 0 < (v i).1 ∧ δ' * (1 + (v i).1) < (v i).2} < ∞ := by
  have hset : {v : MarkVector j | ∀ i : Fin j, 0 < (v i).1 ∧ δ' * (1 + (v i).1) < (v i).2} =
      Set.univ.pi fun _ : Fin j => {p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2} := by
    ext v; simp
  rw [hset]
  have hS_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (measurable_const.mul (measurable_const.add measurable_fst)) measurable_snd)
  rw [paretoMeasure_univ_pi α _ fun _ => hS_meas]
  have hone : ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2},
      ENNReal.ofReal (α * p.2 ^ (-α - 1)) ∂(volume : Measure (ℝ × ℝ)) < ∞ := by
    rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod, lintegral_prod]
    swap
    · exact ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const (-α - 1)))).indicator hS_meas).aemeasurable
    have hinner : ∀ a : ℝ,
        (∫⁻ z, ({p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2}).indicator
          (fun p => ENNReal.ofReal (α * p.2 ^ (-α - 1))) (a, z) ∂volume) =
        (Set.Ioi (0 : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))) a := by
      intro a
      by_cases ha : 0 < a
      · rw [Set.indicator_of_mem (show a ∈ Set.Ioi (0 : ℝ) from ha)]
        have hind : ∀ z, ({p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2}).indicator
            (fun p => ENNReal.ofReal (α * p.2 ^ (-α - 1))) (a, z) =
            (Set.Ioi (δ' * (1 + a))).indicator (fun z => ENNReal.ofReal (α * z ^ (-α - 1))) z := fun z => by
          by_cases hz : δ' * (1 + a) < z
          · rw [Set.indicator_of_mem (show (a, z) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2} from ⟨ha, hz⟩),
              Set.indicator_of_mem (show z ∈ Set.Ioi (δ' * (1 + a)) from hz)]
          · rw [Set.indicator_of_notMem (show (a, z) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2} from fun h => hz h.2),
              Set.indicator_of_notMem (show z ∉ Set.Ioi (δ' * (1 + a)) from hz)]
        simp_rw [hind]
        rw [lintegral_indicator measurableSet_Ioi]
        exact lintegral_pareto_Ioi (by linarith) (mul_pos hδ' (by linarith))
      · rw [Set.indicator_of_notMem (show a ∉ Set.Ioi (0 : ℝ) from ha)]
        have hind : ∀ z, ({p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2}).indicator
            (fun p => ENNReal.ofReal (α * p.2 ^ (-α - 1))) (a, z) = 0 := fun z =>
          Set.indicator_of_notMem (show (a, z) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ δ' * (1 + p.1) < p.2} from fun h => ha h.1) _
        simp_rw [hind, lintegral_zero]
    simp_rw [hinner, lintegral_indicator measurableSet_Ioi]
    -- Bound ∫_{a > 0} (δ' (1 + a))^{-α} da = δ'^{-α} / (α - 1) < ∞
    have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc 0 (n : ℝ) := by
      ext a; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro ha; obtain ⟨n, hn⟩ := exists_nat_ge a; exact ⟨n, ha, hn⟩
      · rintro ⟨_, h1, _⟩; exact h1
    rw [hunion, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
    have hind_iSup : ∀ a : ℝ,
        (⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))) a =
          ⨆ n : ℕ, (Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))) a := by
      intro a
      by_cases ha : a ∈ ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ)
      · rw [Set.indicator_of_mem ha]
        rcases Set.mem_iUnion.mp ha with ⟨n₀, hn₀⟩
        refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ a)
        calc ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))
            = (Set.Ioc (0 : ℝ) (n₀ : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))) a :=
              (Set.indicator_of_mem hn₀ (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α)))).symm
          _ ≤ _ := le_iSup (fun n : ℕ => (Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))) a) n₀
      · rw [Set.indicator_of_notMem ha]
        symm; refine iSup_eq_bot.mpr fun n => ?_
        rw [Set.indicator_of_notMem (fun hn => ha (Set.mem_iUnion.mpr ⟨n, hn⟩))]; rfl
    let g : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α)))
    have hg_meas : ∀ n, Measurable (g n) := fun n =>
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.add measurable_id)).pow_const (-α))).indicator measurableSet_Ioc
    have hg_mono : Monotone g := fun m n hmn a =>
      Set.indicator_le_indicator_of_subset (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)) (fun _ => zero_le) a
    have hfun_eq : (⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun a => ENNReal.ofReal ((δ' * (1 + a)) ^ (-α))) =
        fun a => ⨆ n : ℕ, g n a := funext hind_iSup
    rw [hfun_eq, lintegral_iSup hg_meas hg_mono]
    simp_rw [g, lintegral_indicator measurableSet_Ioc]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := δ' ^ (-α) / (α - 1)))
    have hrew : ∀ a ∈ Set.Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal ((δ' * (1 + a)) ^ (-α)) =
          ENNReal.ofReal (δ' ^ (-α) / (α - 1)) * ENNReal.ofReal ((α - 1) * (1 + a) ^ (-(α - 1) - 1)) := by
      intro a ha
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hδ'.le (by linarith [ha.1])]
      have hne : α - 1 ≠ 0 := by linarith
      have hexp : -(α - 1) - 1 = -α := by ring
      rw [hexp]; field_simp [hne]
    rw [setLIntegral_congr_fun measurableSet_Ioc hrew]
    have hm_shift : Measurable (fun a : ℝ => ENNReal.ofReal ((α - 1) * (1 + a) ^ (-(α - 1) - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add measurable_id).pow_const _))
    rw [lintegral_const_mul _ hm_shift]
    -- Shift by 1: ∫_{0..n} (α-1) (1+a)^{-α} = ∫_{1..n+1} (α-1) u^{-α} = 1 - (n+1)^{-(α-1)} ≤ 1!
    have hshift : ∫⁻ a in Set.Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal ((α - 1) * (1 + a) ^ (-(α - 1) - 1)) ∂volume =
        ∫⁻ u in Set.Ioc (1 : ℝ) (1 + (n : ℝ)),
          ENNReal.ofReal ((α - 1) * u ^ (-(α - 1) - 1)) ∂volume := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
      let f_u : ℝ → ℝ≥0∞ := (Set.Ioc (1 : ℝ) (1 + (n : ℝ))).indicator
        (fun u => ENNReal.ofReal ((α - 1) * u ^ (-(α - 1) - 1)))
      have hf_u_meas : Measurable f_u :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-(α - 1) - 1)))).indicator measurableSet_Ioc
      have hcomp := hmp.lintegral_comp hf_u_meas
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      have heq_f : ∀ a : ℝ,
          (Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun a => ENNReal.ofReal ((α - 1) * (1 + a) ^ (-(α - 1) - 1))) a =
          f_u (1 + a) := fun a => by
        dsimp only [f_u]
        have hmem : a ∈ Set.Ioc (0 : ℝ) (n : ℝ) ↔ 1 + a ∈ Set.Ioc (1 : ℝ) (1 + (n : ℝ)) := by
          simp only [Set.mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases ha : a ∈ Set.Ioc (0 : ℝ) (n : ℝ)
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hmem.mp ha)]
        · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun h => ha (hmem.mpr h))]
      simp_rw [heq_f]
      exact hcomp
    rw [hshift, lintegral_pareto_Ioc (by linarith) zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    calc
      ENNReal.ofReal (δ' ^ (-α) / (α - 1)) * ENNReal.ofReal (1 ^ (-(α - 1)) - (1 + (n : ℝ)) ^ (-(α - 1)))
          ≤ ENNReal.ofReal (δ' ^ (-α) / (α - 1)) * ENNReal.ofReal 1 := by
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            rw [Real.one_rpow]
            linarith [Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) ≤ 1 + n) (-(α - 1))]
      _ = ENNReal.ofReal (δ' ^ (-α) / (α - 1)) := by simp
  exact ENNReal.prod_lt_top fun _ _ => hone

/-- Volume of any hyperplane `{v : MarkVector j | (v i₁).1 = (v i₂).1}` (`i₁ ≠ i₂`) is zero. -/
lemma volume_eq_age_zero {j : ℕ} {i₁ i₂ : Fin j} (hne : i₁ ≠ i₂) :
    (volume : Measure (MarkVector j)) {v | (v i₁).1 = (v i₂).1} = 0 := by
  cases j with
  | zero => exact i₁.elim0
  | succ j' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i₁
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i₁
    have hmeas : MeasurableSet {v : MarkVector (j' + 1) | (v i₁).1 = (v i₂).1} :=
      measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i₁))
        (measurable_fst.comp (measurable_pi_apply i₂))
    rw [← hmp.symm.measure_preimage_equiv]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas.preimage e.symm.measurable)]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    have hsec : (fun p => Prod.mk p u) ⁻¹' (e.symm ⁻¹' {v : MarkVector (j' + 1) | (v i₁).1 = (v (i₁.succAbove k)).1}) =
        {(u k).1} ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨a, z⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [hsec, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Volume of any coordinate-linear graph `{v : MarkVector j | (v i).2 = c * (1 + (v i).1)}` is zero. -/
lemma volume_threshold_line_zero {j : ℕ} (i : Fin j) (c : ℝ) :
    (volume : Measure (MarkVector j)) {v | (v i).2 = c * (1 + (v i).1)} = 0 := by
  cases j with
  | zero => exact i.elim0
  | succ j' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i
    have hmeas : MeasurableSet {v : MarkVector (j' + 1) | (v i).2 = c * (1 + (v i).1)} :=
      measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply i))
        (measurable_const.mul (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))))
    rw [← hmp.symm.measure_preimage_equiv]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas.preimage e.symm.measurable)]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    have hsec : (fun p => Prod.mk p u) ⁻¹' (e.symm ⁻¹' {v : MarkVector (j' + 1) | (v i).2 = c * (1 + (v i).1)}) =
        {p : ℝ × ℝ | p.2 = c * (1 + p.1)} := by
      ext ⟨a, z⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    have hmeas_line : MeasurableSet {p : ℝ × ℝ | p.2 = c * (1 + p.1)} :=
      measurableSet_eq_fun measurable_snd (measurable_const.mul (measurable_const.add measurable_fst))
    rw [hsec, Measure.volume_eq_prod, Measure.prod_apply hmeas_line]
    refine (lintegral_congr fun a => ?_).trans lintegral_zero
    have h1 : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.2 = c * (1 + p.1)} = {c * (1 + a)} := by ext z; simp
    rw [h1, Real.volume_singleton]

/-- Volume of any single-coordinate age hyperplane `{v : MarkVector j | (v i).1 = a}` is zero. -/
lemma volume_const_age_zero {j : ℕ} (i : Fin j) (a : ℝ) :
    (volume : Measure (MarkVector j)) {v | (v i).1 = a} = 0 := by
  cases j with
  | zero => exact i.elim0
  | succ j' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i
    have hmeas : MeasurableSet {v : MarkVector (j' + 1) | (v i).1 = a} :=
      measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) measurable_const
    rw [← hmp.symm.measure_preimage_equiv]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas.preimage e.symm.measurable)]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    have hsec : (fun p => Prod.mk p u) ⁻¹' (e.symm ⁻¹' {v : MarkVector (j' + 1) | (v i).1 = a}) =
        {a} ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨a', z⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    rw [hsec, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Volume of `{v : MarkVector j | (v i).2 = z}` is zero. -/
lemma volume_const_size_zero {j : ℕ} (i : Fin j) (z : ℝ) :
    (volume : Measure (MarkVector j)) {v | (v i).2 = z} = 0 := by
  cases j with
  | zero => exact i.elim0
  | succ j' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ × ℝ) i
    have hmeas : MeasurableSet {v : MarkVector (j' + 1) | (v i).2 = z} :=
      measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply i)) measurable_const
    rw [← hmp.symm.measure_preimage_equiv]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas.preimage e.symm.measurable)]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    have hsec : (fun p => Prod.mk p u) ⁻¹' (e.symm ⁻¹' {v : MarkVector (j' + 1) | (v i).2 = z}) =
        (Set.univ : Set ℝ) ×ˢ {z} := by
      ext ⟨a', z'⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, true_and, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    rw [hsec, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

end ParetoMeasure

section DiscreteBoxConvergence

/-- Integer count in `(a₀ * x, a₁ * x]` divided by `x` converges to `a₁ - a₀` for `0 ≤ a₀ ≤ a₁`. -/
private lemma card_nat_Ioc_div_tendsto {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a₁) :
    Tendsto (fun x : ℝ =>
      (((Finset.Ioc ⌊a₀ * x⌋₊ ⌊a₁ * x⌋₊).card : ℕ) : ℝ) / x) atTop (𝓝 (a₁ - a₀)) := by
  have h1 : Tendsto (fun x : ℝ => (⌊a₁ * x⌋₊ : ℝ) / x) atTop (𝓝 a₁) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun x : ℝ => a₁ - 1 / x) atTop (𝓝 a₁) by
        have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
        simpa only [sub_zero] using (tendsto_const_nhds (x := a₁)).sub hinv)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlt := Nat.lt_floor_add_one (a₁ * x)
      rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_le_iff₀ hx]
      exact Nat.floor_le (mul_nonneg (ha₀.trans ha) hx.le)
  have h0 : Tendsto (fun x : ℝ => (⌊a₀ * x⌋₊ : ℝ) / x) atTop (𝓝 a₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun x : ℝ => a₀ - 1 / x) atTop (𝓝 a₀) by
        have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
        simpa only [sub_zero] using (tendsto_const_nhds (x := a₀)).sub hinv)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlt := Nat.lt_floor_add_one (a₀ * x)
      rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_le_iff₀ hx]
      exact Nat.floor_le (mul_nonneg ha₀ hx.le)
  refine (h1.sub h0).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hle : ⌊a₀ * x⌋₊ ≤ ⌊a₁ * x⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right ha hx.le)
  rw [Nat.card_Ioc, Nat.cast_sub hle, sub_div]

/-- Exact box mass under `Measure.pi (fun _ => μ.map (B 0))` for a scaled service box. -/
private lemma pi_map_service_box {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℤ → Ω → ℝ} {j : ℕ}
    (hB0 : Measurable (B 0)) {z₀ z₁ : Fin j → ℝ} (hz : ∀ i, z₀ i ≤ z₁ i) :
    (Measure.pi fun _ : Fin j => μ.map (B 0)).real
      (Set.univ.pi fun i => Set.Ioc (z₀ i) (z₁ i)) =
        ∏ i : Fin j, (tail μ (B 0) (z₀ i) - tail μ (B 0) (z₁ i)) := by
  rw [measureReal_def, Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply hB0 measurableSet_Ioc]
  have hdiff : B 0 ⁻¹' Set.Ioc (z₀ i) (z₁ i) = {ω | z₀ i < B 0 ω} \ {ω | z₁ i < B 0 ω} := by
    ext ω; simp [Set.mem_Ioc, not_lt]
  have hsub : {ω | z₁ i < B 0 ω} ⊆ {ω | z₀ i < B 0 ω} := fun ω hω => (hz i).trans_lt hω
  rw [hdiff, measure_sdiff hsub (measurableSet_lt measurable_const hB0).nullMeasurableSet (measure_ne_top μ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
  rfl

/-- Normalized discrete product mass on a box `Set.univ.pi (fun i => Ioc (a₀ i) (a₁ i) ×ˢ Ioc (z₀ i) (z₁ i))`
    converges to the Pareto measure of the box. -/
lemma discrete_box_tendsto_paretoMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℤ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hB0 : Measurable (B 0)) (hF : RegularServiceTail α (tail μ (B 0)))
    {j : ℕ} (a₀ a₁ z₀ z₁ : Fin j → ℝ)
    (ha₀ : ∀ i, 0 ≤ a₀ i) (ha : ∀ i, a₀ i ≤ a₁ i)
    (hz₀ : ∀ i, 0 < z₀ i) (hz : ∀ i, z₀ i ≤ z₁ i) :
    Tendsto (fun x : ℝ =>
      ((∏ i : Fin j, ((Finset.Ioc ⌊a₀ i * x⌋₊ ⌊a₁ i * x⌋₊).card : ℝ)) *
        (Measure.pi fun _ : Fin j => μ.map (B 0)).real
          (Set.univ.pi fun i => Set.Ioc (z₀ i * x) (z₁ i * x))) /
        H (tail μ (B 0)) x ^ j)
      atTop (𝓝 (paretoMeasure α j
        (Set.univ.pi fun i => Set.Ioc (a₀ i) (a₁ i) ×ˢ Set.Ioc (z₀ i) (z₁ i))).toReal) := by
  have hpar : (paretoMeasure α j
      (Set.univ.pi fun i => Set.Ioc (a₀ i) (a₁ i) ×ˢ Set.Ioc (z₀ i) (z₁ i))).toReal =
      ∏ i : Fin j, ((a₁ i - a₀ i) * ((z₀ i) ^ (-α) - (z₁ i) ^ (-α))) := by
    rw [paretoMeasure_box_eq hα a₀ a₁ z₀ z₁ ha hz₀ hz, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_ofReal]
    refine mul_nonneg (sub_nonneg.mpr (ha i)) (sub_nonneg.mpr ?_)
    exact Real.rpow_le_rpow_of_nonpos (hz₀ i) (hz i) (by linarith)
  rw [hpar]
  have hfactor : ∀ i : Fin j, Tendsto (fun x : ℝ =>
      (((Finset.Ioc ⌊a₀ i * x⌋₊ ⌊a₁ i * x⌋₊).card : ℝ) / x) *
        ((tail μ (B 0) (z₀ i * x) - tail μ (B 0) (z₁ i * x)) / tail μ (B 0) x))
      atTop (𝓝 ((a₁ i - a₀ i) * ((z₀ i) ^ (-α) - (z₁ i) ^ (-α)))) := fun i => by
    refine (card_nat_Ioc_div_tendsto (ha₀ i) (ha i)).mul ?_
    have h0 := regularServiceTail_ratio hF (hz₀ i)
    have h1 := regularServiceTail_ratio hF ((hz₀ i).trans_le (hz i))
    simpa only [sub_div] using h0.sub h1
  have hprod := tendsto_finsetProd Finset.univ fun i _ => hfactor i
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
  rw [pi_map_service_box hB0 (fun i => mul_le_mul_of_nonneg_right (hz i) hx.le)]
  have hH : H (tail μ (B 0)) x = x * tail μ (B 0) x := rfl
  rw [hH, mul_pow, ← Finset.prod_mul_distrib]
  have hpow : (x ^ j * tail μ (B 0) x ^ j) = ∏ _i : Fin j, (x * tail μ (B 0) x) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp [hx.ne', hFx.ne']

end DiscreteBoxConvergence

section MasterPrescribedMarksLimit

/-- Ordered positive `j`-tuples of natural ages `n : Fin j → ℕ`. -/
def OrderedAges (j : ℕ) : Type := {n : Fin j → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i}

/-- For any `j ≥ 1`, `δ' > 0`, and `x > 0`, the unnormalized tail mass over all ordered tuples
    with `∀ i, B(-n i) > δ' (x + n i)` is summable and bounded by `(∑_{l ≥ 1} F(δ' (x + l)))^j`. -/
lemma summable_ordered_mark_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ α δ' : ℝ}
    (hα : 1 < α) (hδ' : 0 < δ') (_h : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) (j : ℕ) :
    ∃ C > 0, ∀ᶠ x in atTop,
      (∀ (n : Fin j → ℕ),
        (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n i : ℝ))))) ≤
        (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n i : ℝ)))))) ∧
      ∑' n : Fin j → ℕ, (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) ≤
        (C * H (tail μ (B 0)) x) ^ j ∧
      Summable (fun n : Fin j → ℕ => ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) := by
  obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
    riemann_tail_sum_O_H hα hδ' (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
  refine ⟨C_tail, hC_tail, ?_⟩
  filter_upwards [hev_tail, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x htail hx hFx
  have h1_nn : ∀ m : ℕ, 0 ≤ tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ))) := fun _ => tail_nonneg _ _ _
  have h1_lt_top : (∑' m : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ))))) ≠ ∞ :=
    ne_of_lt (htail.trans_lt ENNReal.ofReal_lt_top)
  have h1_sum : Summable (fun m : ℕ => tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ)))) :=
    ENNReal.summable_toReal h1_lt_top |>.congr fun m => ENNReal.toReal_ofReal (h1_nn m)
  have hprod_enn : ∀ k : ℕ,
      (∑' n : Fin k → ℕ, ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ))))) =
        (∑' m : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ))))) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
        { toFun := fun n => (n 0, fun i => n i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun n => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => by ext <;> rfl }
      rw [← e.symm.tsum_eq]
      have hsplit : ∀ p : ℕ × (Fin k → ℕ),
          (∏ i : Fin (k + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((e.symm p) i + 1 : ℕ) : ℝ))))) =
          ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.1 + 1 : ℕ) : ℝ)))) *
            ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.2 i + 1 : ℕ) : ℝ)))) := fun p => by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hsplit]
      rw [ENNReal.tsum_prod', pow_succ']
      simp_rw [ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right]
  have hprod_lt_top :
      (∑' n : Fin j → ℕ, ENNReal.ofReal (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ))))) ≠ ∞ := by
    have hrew : ∀ n : Fin j → ℕ,
        ENNReal.ofReal (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) =
        ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) := fun n =>
      ENNReal.ofReal_prod_of_nonneg fun i _ => h1_nn (n i)
    simp_rw [hrew, hprod_enn j]
    exact ENNReal.pow_ne_top h1_lt_top
  have hsum_real : Summable (fun n : Fin j → ℕ =>
      ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) :=
    (ENNReal.summable_toReal hprod_lt_top).congr fun n =>
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h1_nn (n i))
  refine ⟨fun _ => le_rfl, ?_, hsum_real⟩
  have hrew : ∀ n : Fin j → ℕ,
      ENNReal.ofReal (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) =
      ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) := fun n =>
    ENNReal.ofReal_prod_of_nonneg fun i _ => h1_nn (n i)
  have hle_enn : ∑' n : Fin j → ℕ, ENNReal.ofReal (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) ≤
      ENNReal.ofReal ((C_tail * H (tail μ (B 0)) x) ^ j) := by
    simp_rw [hrew, hprod_enn j]
    rw [ENNReal.ofReal_pow (mul_nonneg hC_tail.le (show 0 ≤ H (tail μ (B 0)) x from mul_nonneg hx.le hFx.le))]
    exact pow_le_pow_left' htail j
  have htsum_eq : ∑' n : Fin j → ℕ, (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) =
      (∑' n : Fin j → ℕ, ENNReal.ofReal (∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ))))).toReal := by
    rw [← ENNReal.toReal_ofReal (tsum_nonneg fun n => Finset.prod_nonneg fun i _ => h1_nn (n i)),
      ENNReal.ofReal_tsum_of_nonneg (fun n => Finset.prod_nonneg fun i _ => h1_nn (n i)) hsum_real]
  rw [htsum_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hC_tail.le (mul_nonneg hx.le hFx.le)) j))

/-- Tail bound for ordered age tuples with oldest age `n 0 > ⌊K * x⌋₊`. -/
private lemma age_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℤ → Ω → ℝ} {α δ' : ℝ}
    (hα : 1 < α) (hδ' : 0 < δ') (hF : RegularServiceTail α (tail μ (B 0)))
    {j : ℕ} (hj : 0 < j) :
    ∃ C > 0, ∀ K : ℕ, ∀ᶠ x in atTop,
      (∑' n : {n : Fin j → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
        ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) /
          H (tail μ (B 0)) x ^ j ≤
        C * ((K : ℝ) + 1 / 2) ^ (-(α - 1)) := by
  obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
    riemann_tail_sum_O_H hα hδ' (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
  refine ⟨2 * C_tail ^ j, by positivity, fun K => ?_⟩
  have hKh_pos : (0 : ℝ) < (K : ℝ) + 1 / 2 := by positivity
  have htail_K : ∀ᶠ x in atTop,
      ∑' m : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (((K : ℝ) + 1 / 2) * x + ((m + 1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x)) :=
    (tendsto_id.const_mul_atTop hKh_pos).eventually hev_tail
  have hratio := regularServiceTail_H_ratio hF hKh_pos
  have hratio_le : ∀ᶠ x in atTop,
      H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x) / H (tail μ (B 0)) x ≤
        2 * ((K : ℝ) + 1 / 2) ^ (-(α - 1)) := by
    have hpos : 0 < ((K : ℝ) + 1 / 2) ^ (-(α - 1)) := Real.rpow_pos_of_pos hKh_pos _
    filter_upwards [hratio.eventually (gt_mem_nhds
      (show ((K : ℝ) + 1 / 2) ^ (-(α - 1)) < 2 * ((K : ℝ) + 1 / 2) ^ (-(α - 1)) by linarith))]
      with x hx; exact hx.le
  filter_upwards [hev_tail, htail_K, hratio_le, eventually_gt_atTop (2 : ℝ), regularServiceTail_pos hF]
    with x htail htailK hrat hx2 hFx
  have hx : 0 < x := by linarith
  have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
  have h1_nn : ∀ m : ℕ, 0 ≤ tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ))) := fun _ => tail_nonneg _ _ _
  cases j with
  | zero => omega
  | succ j' =>
    have hshift_first :
        (∑' m : {m : ℕ // ⌊(K : ℝ) * x⌋₊ < m + 1},
          ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((m.1 + 1 : ℕ) : ℝ))))) ≤
        ∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (((K : ℝ) + 1 / 2) * x + ((r + 1 : ℕ) : ℝ)))) := by
      let e0 : ℕ ≃ {m : ℕ // ⌊(K : ℝ) * x⌋₊ < m + 1} :=
        { toFun := fun r => ⟨⌊(K : ℝ) * x⌋₊ + r, by omega⟩
          invFun := fun m => m.1 - ⌊(K : ℝ) * x⌋₊
          left_inv := fun r => Nat.add_sub_cancel_left _ _
          right_inv := fun m => Subtype.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ m.2)) }
      rw [← e0.tsum_eq]
      refine ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal (tail_antitone μ (B 0) ?_)
      refine mul_le_mul_of_nonneg_left ?_ hδ'.le
      have hfl : (K : ℝ) * x < (⌊(K : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [e0, Equiv.coe_fn_mk]
      push_cast
      linarith
    have hprod_rest : ∀ k : ℕ,
        (∑' n : Fin k → ℕ, ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ))))) =
          (∑' m : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ))))) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
          { toFun := fun n => (n 0, fun i => n i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun n => funext fun i => Fin.cases rfl (fun _ => rfl) i
            right_inv := fun p => by ext <;> rfl }
        rw [← e.symm.tsum_eq]
        have hsplit : ∀ p : ℕ × (Fin k → ℕ),
            (∏ i : Fin (k + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((e.symm p) i + 1 : ℕ) : ℝ))))) =
            ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.1 + 1 : ℕ) : ℝ)))) *
              ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.2 i + 1 : ℕ) : ℝ)))) := fun p => by
          rw [Fin.prod_univ_succ]; rfl
        simp_rw [hsplit]
        rw [ENNReal.tsum_prod', pow_succ']
        simp_rw [ENNReal.tsum_mul_left, ih]
        rw [ENNReal.tsum_mul_right]
    let eAll : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1} ≃
        {m : ℕ // ⌊(K : ℝ) * x⌋₊ < m + 1} × (Fin j' → ℕ) :=
      { toFun := fun n => (⟨n.1 0, n.2⟩, fun i => n.1 i.succ)
        invFun := fun p => ⟨Fin.cons p.1.1 p.2, p.1.2⟩
        left_inv := fun n => Subtype.ext (by ext i; refine Fin.cases rfl (fun _ => rfl) i)
        right_inv := fun p => by ext <;> rfl }
    have henn_bound :
        (∑' n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
          ENNReal.ofReal (∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ))))) ≤
        ENNReal.ofReal (C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x)) *
          ENNReal.ofReal ((C_tail * H (tail μ (B 0)) x) ^ j') := by
      have hrew : ∀ n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
          ENNReal.ofReal (∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) =
          ∏ i : Fin (j' + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) := fun n =>
        ENNReal.ofReal_prod_of_nonneg fun i _ => h1_nn (n.1 i)
      simp_rw [hrew]
      rw [← eAll.symm.tsum_eq]
      have hsplit : ∀ p : {m : ℕ // ⌊(K : ℝ) * x⌋₊ < m + 1} × (Fin j' → ℕ),
          (∏ i : Fin (j' + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((eAll.symm p).1 i + 1 : ℕ) : ℝ))))) =
          ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.1.1 + 1 : ℕ) : ℝ)))) *
            ∏ i : Fin j', ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.2 i + 1 : ℕ) : ℝ)))) := fun p => by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hsplit]
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, hprod_rest j']
      rw [ENNReal.tsum_mul_right]
      refine mul_le_mul' (hshift_first.trans htailK) ?_
      rw [ENNReal.ofReal_pow (mul_nonneg hC_tail.le hHx.le)]
      exact pow_le_pow_left' htail j'
    have hsum_real : Summable (fun n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1} =>
        ∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) := by
      have hne_top : (∑' n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
          ENNReal.ofReal (∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ))))) ≠ ∞ :=
        ne_of_lt (henn_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
      exact (ENNReal.summable_toReal hne_top).congr fun n =>
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h1_nn (n.1 i))
    have htsum_le : (∑' n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
        ∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) ≤
        (C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x)) * (C_tail * H (tail μ (B 0)) x) ^ j' := by
      rw [← ENNReal.toReal_ofReal (tsum_nonneg fun n => Finset.prod_nonneg fun i _ => h1_nn (n.1 i)),
        ENNReal.ofReal_tsum_of_nonneg (fun n => Finset.prod_nonneg fun i _ => h1_nn (n.1 i)) hsum_real]
      have hHK_nn : 0 ≤ C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x) :=
        mul_nonneg hC_tail.le (mul_nonneg (mul_pos hKh_pos hx).le (tail_nonneg _ _ _))
      have hHj_nn : 0 ≤ (C_tail * H (tail μ (B 0)) x) ^ j' := pow_nonneg (mul_nonneg hC_tail.le hHx.le) j'
      have hprod_ofReal : ENNReal.ofReal (C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x)) *
          ENNReal.ofReal ((C_tail * H (tail μ (B 0)) x) ^ j') =
          ENNReal.ofReal ((C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x)) *
            (C_tail * H (tail μ (B 0)) x) ^ j') :=
        (ENNReal.ofReal_mul hHK_nn).symm
      rw [hprod_ofReal] at henn_bound
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_bound).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hHK_nn hHj_nn))
    have hdiv_le : (∑' n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
        ∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) /
          H (tail μ (B 0)) x ^ (j' + 1) ≤
        C_tail ^ (j' + 1) * (H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x) / H (tail μ (B 0)) x) := by
      rw [div_le_iff₀ (pow_pos hHx _)]
      have hring : C_tail ^ (j' + 1) * (H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x) / H (tail μ (B 0)) x) *
          H (tail μ (B 0)) x ^ (j' + 1) =
          (C_tail * H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x)) * (C_tail * H (tail μ (B 0)) x) ^ j' := by
        rw [mul_pow, pow_succ, pow_succ]
        field_simp [hHx.ne']
      linarith
    calc
      (∑' n : {n : Fin (j' + 1) → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
          ∏ i : Fin (j' + 1), tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) /
          H (tail μ (B 0)) x ^ (j' + 1)
          ≤ C_tail ^ (j' + 1) * (H (tail μ (B 0)) (((K : ℝ) + 1 / 2) * x) / H (tail μ (B 0)) x) := hdiv_le
      _ ≤ C_tail ^ (j' + 1) * (2 * ((K : ℝ) + 1 / 2) ^ (-(α - 1))) :=
            mul_le_mul_of_nonneg_left hrat (pow_nonneg hC_tail.le _)
      _ = 2 * C_tail ^ (j' + 1) * ((K : ℝ) + 1 / 2) ^ (-(α - 1)) := by ring

/-- Factoring a finite product sum over `Fintype.piFinset S` into `∏ i, ∑ m ∈ S i, f i m`. -/
private lemma piFinset_sum_prod :
    ∀ {j : ℕ} (S : Fin j → Finset ℕ) (f : Fin j → ℕ → ℝ),
      (∑ n ∈ Fintype.piFinset S, ∏ i : Fin j, f i (n i)) =
        ∏ i : Fin j, ∑ m ∈ S i, f i m := by
  intro j
  induction j with
  | zero =>
    intro S f
    have hcard : Fintype.piFinset S = {Fin.elim0} := by
      ext n; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hcard]; simp
  | succ j ih =>
    intro S f
    rw [Fin.prod_univ_succ, ← ih (fun i => S i.succ) (fun i => f i.succ)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun n : Fin (j + 1) → ℕ => (n 0, fun i : Fin j => n i.succ))
      (fun p : ℕ × (Fin j → ℕ) => Fin.cons p.1 p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Fintype.mem_piFinset] at hn
      exact Finset.mem_product.mpr ⟨hn 0, Fintype.mem_piFinset.mpr fun i => hn i.succ⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Fintype.mem_piFinset] at hp2 ⊢
      exact Fin.cases hp1 hp2
    · intro n _; ext i; refine Fin.cases rfl (fun _ => rfl) i
    · intro p _; ext <;> rfl
    · intro n _; rw [Fin.prod_univ_succ]

/-- Tail bound for bounded-age tuples where coordinate `i₀` has age `≤ ⌊M_age * x⌋₊` and
    service `> z_cut * x`, while all other coordinates have age in `[1, N_other]` and
    service `> δ' * (x + n i)`. Handles both the size tail (`M_age = K, z_cut = R`)
    and the small-age strip (`M_age = η, z_cut = δ'`). -/
private lemma single_coord_override_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℤ → Ω → ℝ} {α δ' : ℝ}
    (hα : 1 < α) (hδ' : 0 < δ') (hF : RegularServiceTail α (tail μ (B 0)))
    {j : ℕ} (hj : 0 < j) :
    ∃ C > 0, ∀ (M_age z_cut : ℝ), 0 < M_age → 0 < z_cut → ∀ᶠ x in atTop,
      ∀ (N_other : ℕ),
      (∑ i₀ : Fin j,
        ∑ n ∈ Fintype.piFinset (fun i : Fin j =>
            if i = i₀ then Finset.Icc 1 ⌊M_age * x⌋₊ else Finset.Icc 1 N_other),
          (tail μ (B 0) (z_cut * x)) *
            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n i : ℝ)))) /
          H (tail μ (B 0)) x ^ j ≤
        C * M_age * z_cut ^ (-α) := by
  obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
    riemann_tail_sum_O_H hα hδ' (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
  refine ⟨2 * (j : ℝ) * C_tail ^ (j - 1), by positivity, fun M_age z_cut hM hz => ?_⟩
  have hrat := regularServiceTail_ratio hF hz
  have hrat_le : ∀ᶠ x in atTop, tail μ (B 0) (z_cut * x) / tail μ (B 0) x ≤ 2 * z_cut ^ (-α) := by
    have hpos : 0 < z_cut ^ (-α) := Real.rpow_pos_of_pos hz _
    filter_upwards [hrat.eventually (gt_mem_nhds (show z_cut ^ (-α) < 2 * z_cut ^ (-α) by linarith))]
      with x hx; exact hx.le
  filter_upwards [hev_tail, hrat_le, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
    with x htail hF_rat hx hFx N_other
  have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
  have h1_sum_le : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, tail μ (B 0) (δ' * (x + (m : ℝ))) ≤
      C_tail * H (tail μ (B 0)) x := by
    intro N
    have h1_nn : ∀ m : ℕ, 0 ≤ tail μ (B 0) (δ' * (x + ((m + 1 : ℕ) : ℝ))) := fun _ => tail_nonneg _ _ _
    have hshift : ∑ m ∈ Finset.Icc 1 N, tail μ (B 0) (δ' * (x + (m : ℝ))) =
        ∑ r ∈ Finset.range N, tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm; omega
      · intro r _; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        have : m - 1 + 1 = m := by omega
        rw [this]
    rw [hshift]
    have hle_enn : ENNReal.ofReal (∑ r ∈ Finset.range N, tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (C_tail * H (tail μ (B 0)) x) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => h1_nn r]
      exact (ENNReal.sum_le_tsum (Finset.range N)).trans htail
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_tail.le hHx.le)).mp hle_enn
  have heach : ∀ i₀ : Fin j,
      (∑ n ∈ Fintype.piFinset (fun i : Fin j =>
          if i = i₀ then Finset.Icc 1 ⌊M_age * x⌋₊ else Finset.Icc 1 N_other),
        (tail μ (B 0) (z_cut * x)) *
          ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n i : ℝ)))) ≤
      (M_age * x * tail μ (B 0) (z_cut * x)) * (C_tail * H (tail μ (B 0)) x) ^ (j - 1) := by
    intro i₀
    let S : Fin j → Finset ℕ := fun i =>
      if i = i₀ then Finset.Icc 1 ⌊M_age * x⌋₊ else Finset.Icc 1 N_other
    let f : Fin j → ℕ → ℝ := fun i m =>
      if i = i₀ then tail μ (B 0) (z_cut * x) else tail μ (B 0) (δ' * (x + (m : ℝ)))
    have hrew : ∀ n : Fin j → ℕ,
        (tail μ (B 0) (z_cut * x)) *
          ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n i : ℝ))) =
        ∏ i : Fin j, f i (n i) := fun n => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [f, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
    simp_rw [hrew]
    change (∑ n ∈ Fintype.piFinset S, ∏ i : Fin j, f i (n i)) ≤ _
    rw [piFinset_sum_prod S f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0_eq : ∑ m ∈ S i₀, f i₀ m = (⌊M_age * x⌋₊ : ℝ) * tail μ (B 0) (z_cut * x) := by
      simp only [S, f, ↓reduceIte, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h0_le : ∑ m ∈ S i₀, f i₀ m ≤ M_age * x * tail μ (B 0) (z_cut * x) := by
      rw [h0_eq]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hM.le hx.le)) (tail_nonneg _ _ _)
    have hrest_le : ∏ i ∈ Finset.univ.erase i₀, ∑ m ∈ S i, f i m ≤
        (C_tail * H (tail μ (B 0)) x) ^ (j - 1) := by
      have hcard : (Finset.univ.erase i₀).card = j - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun m _ => by
          dsimp only [f]; split_ifs <;> exact tail_nonneg _ _ _) (fun i hi => ?_)
      simp only [S, f, if_neg (Finset.ne_of_mem_erase hi)]
      exact h1_sum_le N_other
    exact mul_le_mul h0_le hrest_le
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun m _ => by
        dsimp only [f]; split_ifs <;> exact tail_nonneg _ _ _)
      (mul_nonneg (mul_nonneg hM.le hx.le) (tail_nonneg _ _ _))
  have hsum_le : (∑ i₀ : Fin j,
      ∑ n ∈ Fintype.piFinset (fun i : Fin j =>
          if i = i₀ then Finset.Icc 1 ⌊M_age * x⌋₊ else Finset.Icc 1 N_other),
        (tail μ (B 0) (z_cut * x)) *
          ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n i : ℝ)))) ≤
      (j : ℝ) * ((M_age * x * tail μ (B 0) (z_cut * x)) * (C_tail * H (tail μ (B 0)) x) ^ (j - 1)) := by
    calc
      _ ≤ ∑ _i₀ : Fin j, ((M_age * x * tail μ (B 0) (z_cut * x)) * (C_tail * H (tail μ (B 0)) x) ^ (j - 1)) :=
            Finset.sum_le_sum fun i₀ _ => heach i₀
      _ = (j : ℝ) * ((M_age * x * tail μ (B 0) (z_cut * x)) * (C_tail * H (tail μ (B 0)) x) ^ (j - 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (pow_pos hHx j)]
  have hpow_split : H (tail μ (B 0)) x ^ j = (x * tail μ (B 0) x) * H (tail μ (B 0)) x ^ (j - 1) := by
    cases j with
    | zero => omega
    | succ j' => rw [pow_succ', Nat.add_sub_cancel]; rfl
  have hF_le : tail μ (B 0) (z_cut * x) ≤ 2 * z_cut ^ (-α) * tail μ (B 0) x :=
    (div_le_iff₀ hFx).mp hF_rat
  have hring : 2 * (j : ℝ) * C_tail ^ (j - 1) * M_age * z_cut ^ (-α) * H (tail μ (B 0)) x ^ j =
      (j : ℝ) * ((M_age * x * (2 * z_cut ^ (-α) * tail μ (B 0) x)) * (C_tail * H (tail μ (B 0)) x) ^ (j - 1)) := by
    rw [hpow_split, mul_pow]; ring
  rw [hring]
  refine hsum_le.trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF_le (mul_nonneg hM.le hx.le))
      (pow_nonneg (mul_nonneg hC_tail.le hHx.le) _))
    (Nat.cast_nonneg j)

/-- Closed null boundary set combining non-admissible hyperplanes, `{fluidDelay = 1}`,
    the threshold curves `{z_i = δ' (1 + a_i)}`, and `frontier G`. -/
private def markBoundary (s j : ℕ) (ρ δ' : ℝ) (G : Set (MarkVector j)) : Set (MarkVector j) :=
  ((⋃ i₁ : Fin j, ⋃ i₂ : Fin j, ⋃ (_ : i₁ ≠ i₂), {v : MarkVector j | (v i₁).1 = (v i₂).1}) ∪
   (⋃ i : Fin j, {v : MarkVector j | (v i).1 = 0}) ∪
   (⋃ i : Fin j, {v : MarkVector j | (v i).2 = 0}) ∪
   {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v = 1}) ∪
  (⋃ i : Fin j, {v : MarkVector j | (v i).2 = δ' * (1 + (v i).1)}) ∪
  frontier G

private lemma isClosed_markBoundary {s j : ℕ} (hs : 1 ≤ s) {ρ δ' : ℝ} (hρ : 0 < ρ)
    (G : Set (MarkVector j)) :
    IsClosed (markBoundary s j ρ δ' G) := by
  let H_adm : Set (MarkVector j) :=
    (⋃ i₁ : Fin j, ⋃ i₂ : Fin j, ⋃ (_ : i₁ ≠ i₂), {v : MarkVector j | (v i₁).1 = (v i₂).1}) ∪
    (⋃ i : Fin j, {v : MarkVector j | (v i).1 = 0}) ∪
    (⋃ i : Fin j, {v : MarkVector j | (v i).2 = 0})
  have hH_closed : IsClosed H_adm := by
    refine (IsClosed.union (IsClosed.union ?_ ?_) ?_)
    · exact isClosed_iUnion_of_finite fun i₁ => isClosed_iUnion_of_finite fun i₂ =>
        isClosed_iUnion_of_finite fun _ =>
          isClosed_eq (continuous_fst.comp (continuous_apply i₁))
            (continuous_fst.comp (continuous_apply i₂))
    · exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (continuous_fst.comp (continuous_apply i)) continuous_const
    · exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (continuous_snd.comp (continuous_apply i)) continuous_const
  have h1_closed : IsClosed (H_adm ∪ {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v = 1}) := by
    rw [← closure_subset_iff_isClosed, closure_union, hH_closed.closure_eq]
    intro v hv
    rcases hv with hvH | hvcl
    · exact Or.inl hvH
    · by_cases hvH' : v ∈ H_adm
      · exact Or.inl hvH'
      · right
        -- v ∈ closure {admissibleMarks ∧ fluidDelay = 1} and v ∉ H_adm ⟹ admissibleMarks v!
        have hv_adm_cl : v ∈ closure {u : MarkVector j | admissibleMarks u} :=
          closure_mono (fun _ hu => hu.1) hvcl
        have hv_adm : admissibleMarks v := by
          refine ⟨fun i₁ i₂ hlt => ?_, fun i => ⟨?_, ?_⟩⟩
          · have hle : (v i₂).1 ≤ (v i₁).1 := by
              have hcl : IsClosed {u : MarkVector j | (u i₂).1 ≤ (u i₁).1} :=
                isClosed_le (continuous_fst.comp (continuous_apply i₂))
                  (continuous_fst.comp (continuous_apply i₁))
              exact hcl.closure_subset_iff.mpr (fun u hu => (hu.1 hlt).le) hv_adm_cl
            have hne : (v i₁).1 ≠ (v i₂).1 := fun heq =>
              hvH' (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂, Set.mem_iUnion.mpr ⟨hlt.ne, heq⟩⟩⟩)))
            exact lt_of_le_of_ne hle hne.symm
          · have hnn : 0 ≤ (v i).1 := by
              have hcl : IsClosed {u : MarkVector j | 0 ≤ (u i).1} :=
                isClosed_le continuous_const (continuous_fst.comp (continuous_apply i))
              exact hcl.closure_subset_iff.mpr (fun u hu => (hu.2 i).1.le) hv_adm_cl
            have hne : (v i).1 ≠ 0 := fun heq =>
              hvH' (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, heq⟩)))
            exact lt_of_le_of_ne hnn hne.symm
          · have hnn : 0 ≤ (v i).2 := by
              have hcl : IsClosed {u : MarkVector j | 0 ≤ (u i).2} :=
                isClosed_le continuous_const (continuous_snd.comp (continuous_apply i))
              exact hcl.closure_subset_iff.mpr (fun u hu => (hu.2 i).2.le) hv_adm_cl
            have hne : (v i).2 ≠ 0 := fun heq =>
              hvH' (Or.inr (Set.mem_iUnion.mpr ⟨i, heq⟩))
            exact lt_of_le_of_ne hnn hne.symm
        refine ⟨hv_adm, ?_⟩
        have hcont_at : ContinuousAt (fluidDelay s ρ) v :=
          (continuousOn_fluidDelay hs hρ).continuousAt ((isOpen_admissibleMarks j).mem_nhds hv_adm)
        have hmem_pre : v ∈ closure ((fluidDelay s ρ) ⁻¹' {1}) :=
          closure_mono (fun _ hu => hu.2) hvcl
        have hnhds := mem_closure_iff_clusterPt.mp hmem_pre
        have h1 : (1 : ℝ) = fluidDelay s ρ v := by
          have htend : Tendsto (fluidDelay s ρ) (𝓝 v) (𝓝 (fluidDelay s ρ v)) := hcont_at.tendsto
          -- Every neighborhood of fluidDelay s ρ v meets {1}, so fluidDelay s ρ v = 1!
          by_contra hne
          have hsep := isOpen_ne (x := (1 : ℝ)) |>.mem_nhds (Ne.symm hne)
          have hpre_open := htend hsep
          rcases mem_closure_iff_nhds.mp hmem_pre _ hpre_open with ⟨u, hu1, hu2⟩
          exact hu1 hu2
        exact h1.symm
  have h2_closed : IsClosed (⋃ i : Fin j, {v : MarkVector j | (v i).2 = δ' * (1 + (v i).1)}) :=
    isClosed_iUnion_of_finite fun i =>
      isClosed_eq (continuous_snd.comp (continuous_apply i))
        (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))
  exact (h1_closed.union h2_closed).union isClosed_frontier

private lemma volume_markBoundary_zero {s j : ℕ} (hs : 1 ≤ s) {ρ δ' : ℝ} (hρ : 0 < ρ)
    {G : Set (MarkVector j)} (hG_bdry : (volume : Measure (MarkVector j)) (frontier G) = 0) :
    (volume : Measure (MarkVector j)) (markBoundary s j ρ δ' G) = 0 := by
  unfold markBoundary
  refine measure_union_null (measure_union_null (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) ?_) hG_bdry
  · exact measure_iUnion_null fun i₁ => measure_iUnion_null fun i₂ =>
      measure_iUnion_null fun hne => volume_eq_age_zero hne
  · exact measure_iUnion_null fun i => volume_const_age_zero i 0
  · exact measure_iUnion_null fun i => volume_const_size_zero i 0
  · exact volume_fluidDelay_eq_one_zero hs hρ
  · exact measure_iUnion_null fun i => volume_threshold_line_zero i δ'

/-- Connectedness dichotomy for any compact connected cube `K` disjoint from `markBoundary`. -/
private lemma cube_trichotomy_of_disjoint_boundary {s j : ℕ} (hs : 1 ≤ s) {ρ δ' : ℝ} (hρ : 0 < ρ)
    {G : Set (MarkVector j)} {K : Set (MarkVector j)} (hK_conn : IsConnected K)
    (hdisj : Disjoint K (markBoundary s j ρ δ' G)) :
    (K ⊆ {v | admissibleMarks v ∧ 1 < fluidDelay s ρ v ∧ ∀ i, δ' * (1 + (v i).1) < (v i).2} ∩ interior G) ∨
    (K ⊆ {v | admissibleMarks v ∧ fluidDelay s ρ v < 1}) ∨
    (Disjoint K ({v | admissibleMarks v ∧ ∀ i, δ' * (1 + (v i).1) < (v i).2} ∩ G)) := by
  rcases hK_conn.nonempty with ⟨v₀, hv₀⟩
  -- Helper: a continuous function on connected K that never hits 0 has constant strict sign
  have hsign : ∀ (f : MarkVector j → ℝ), ContinuousOn f K → (∀ v ∈ K, f v ≠ 0) →
      (∀ v ∈ K, 0 < f v) ∨ (∀ v ∈ K, f v < 0) := by
    intro f hf hne
    have hconn_im : IsPreconnected (f '' K) := hK_conn.isPreconnected.image f hf
    by_cases h0 : 0 < f v₀
    · left
      intro v hv
      by_contra hle
      have hlt : f v < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne v hv)
      have h0_mem : (0 : ℝ) ∈ f '' K :=
        hconn_im.Icc_subset ⟨v, hv, rfl⟩ ⟨v₀, hv₀, rfl⟩ ⟨hlt.le, h0.le⟩
      rcases h0_mem with ⟨u, hu, hfu⟩
      exact hne u hu hfu
    · right
      have hlt0 : f v₀ < 0 := lt_of_le_of_ne (not_lt.mp h0) (hne v₀ hv₀)
      intro v hv
      by_contra hge
      have hgt : 0 < f v := lt_of_le_of_ne (not_lt.mp hge) (hne v hv).symm
      have h0_mem : (0 : ℝ) ∈ f '' K :=
        hconn_im.Icc_subset ⟨v₀, hv₀, rfl⟩ ⟨v, hv, rfl⟩ ⟨hlt0.le, hgt.le⟩
      rcases h0_mem with ⟨u, hu, hfu⟩
      exact hne u hu hfu
  have hnot_bdry : ∀ v ∈ K, v ∉ markBoundary s j ρ δ' G := fun v hv => Set.disjoint_left.mp hdisj hv
  -- Check admissibleMarks on K: either all in or all out
  have hadm_dich : (∀ v ∈ K, admissibleMarks v) ∨ (∀ v ∈ K, ¬ admissibleMarks v) := by
    by_cases hv0_adm : admissibleMarks v₀
    · left
      intro v hv
      refine ⟨fun i₁ i₂ hlt => ?_, fun i => ⟨?_, ?_⟩⟩
      · have hsgn := hsign (fun u => (u i₁).1 - (u i₂).1)
          ((continuous_fst.comp (continuous_apply i₁)).sub (continuous_fst.comp (continuous_apply i₂))).continuousOn
          (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂, Set.mem_iUnion.mpr ⟨hlt.ne, sub_eq_zero.mp heq⟩⟩⟩)))))))
        rcases hsgn with hpos | hneg
        · exact sub_pos.mp (hpos v hv)
        · linarith [hneg v₀ hv₀, hv0_adm.1 hlt]
      · have hsgn := hsign (fun u => (u i).1)
          (continuous_fst.comp (continuous_apply i)).continuousOn
          (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨i, heq⟩)))))))
        rcases hsgn with hpos | hneg
        · exact hpos v hv
        · linarith [hneg v₀ hv₀, (hv0_adm.2 i).1]
      · have hsgn := hsign (fun u => (u i).2)
          (continuous_snd.comp (continuous_apply i)).continuousOn
          (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨i, heq⟩))))))
        rcases hsgn with hpos | hneg
        · exact hpos v hv
        · linarith [hneg v₀ hv₀, (hv0_adm.2 i).2]
    · right
      intro v hv hv_adm
      apply hv0_adm
      -- Repeat using v as witness
      refine ⟨fun i₁ i₂ hlt => ?_, fun i => ⟨?_, ?_⟩⟩
      · have hsgn := hsign (fun u => (u i₁).1 - (u i₂).1)
          ((continuous_fst.comp (continuous_apply i₁)).sub (continuous_fst.comp (continuous_apply i₂))).continuousOn
          (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂, Set.mem_iUnion.mpr ⟨hlt.ne, sub_eq_zero.mp heq⟩⟩⟩)))))))
        rcases hsgn with hpos | hneg
        · exact sub_pos.mp (hpos v₀ hv₀)
        · linarith [hneg v hv, hv_adm.1 hlt]
      · have hsgn := hsign (fun u => (u i).1)
          (continuous_fst.comp (continuous_apply i)).continuousOn
          (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨i, heq⟩)))))))
        rcases hsgn with hpos | hneg
        · exact hpos v₀ hv₀
        · linarith [hneg v hv, (hv_adm.2 i).1]
      · have hsgn := hsign (fun u => (u i).2)
          (continuous_snd.comp (continuous_apply i)).continuousOn
          (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨i, heq⟩))))))
        rcases hsgn with hpos | hneg
        · exact hpos v₀ hv₀
        · linarith [hneg v hv, (hv_adm.2 i).2]
  rcases hadm_dich with hadm | hnot_adm
  · -- Check fluidDelay > 1 vs < 1 on K
    have hfl_dich := hsign (fun u => fluidDelay s ρ u - 1)
      (((continuousOn_fluidDelay hs hρ).mono hadm).sub continuousOn_const)
      (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inl (Or.inr ⟨hadm u hu, sub_eq_zero.mp heq⟩))))
    rcases hfl_dich with hgt1 | hlt1
    · -- Check threshold lines z_i > δ'(1 + a_i)
      have hthr_dich : (∀ v ∈ K, ∀ i, δ' * (1 + (v i).1) < (v i).2) ∨
          (∃ i, ∀ v ∈ K, (v i).2 < δ' * (1 + (v i).1)) := by
        by_cases hall : ∀ i : Fin j, δ' * (1 + (v₀ i).1) < (v₀ i).2
        · left
          intro v hv i
          have hsgn := hsign (fun u => (u i).2 - δ' * (1 + (u i).1))
            ((continuous_snd.comp (continuous_apply i)).sub
              (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))).continuousOn
            (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, sub_eq_zero.mp heq⟩))))
          rcases hsgn with hpos | hneg
          · exact sub_pos.mp (hpos v hv)
          · linarith [hneg v₀ hv₀, hall i]
        · push Not at hall
          rcases hall with ⟨i, hi⟩
          right
          refine ⟨i, fun v hv => ?_⟩
          have hsgn := hsign (fun u => (u i).2 - δ' * (1 + (u i).1))
            ((continuous_snd.comp (continuous_apply i)).sub
              (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))).continuousOn
            (fun u hu heq => hnot_bdry u hu (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, sub_eq_zero.mp heq⟩))))
          rcases hsgn with hpos | hneg
          · linarith [hpos v₀ hv₀, hi]
          · exact sub_neg.mp (hneg v hv)
      rcases hthr_dich with hthr_in | ⟨i, hthr_out⟩
      · -- Check interior G vs (closure G)ᶜ
        have hcov : K ⊆ interior G ∪ (closure G)ᶜ := by
          intro v hv
          by_cases hcl : v ∈ closure G
          · left
            by_contra hint
            exact hnot_bdry v hv (Or.inr ⟨hcl, hint⟩)
          · exact Or.inr hcl
        have hG_dich : K ⊆ interior G ∨ K ⊆ (closure G)ᶜ := by
          have := hK_conn.isPreconnected.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
            (Set.disjoint_iff.mpr fun v ⟨hv1, hv2⟩ => hv2 (interior_subset_closure hv1)) hcov
          by_cases h1 : (K ∩ interior G).Nonempty
          · left
            intro v hv
            by_contra hnot
            have h2 : (K ∩ (closure G)ᶜ).Nonempty := ⟨v, hv, by
              rcases hcov hv with h | h
              · exact absurd h hnot
              · exact h⟩
            have hinter := hK_conn.isPreconnected (interior G) (closure G)ᶜ isOpen_interior
              isClosed_closure.isOpen_compl hcov h1 h2
            rcases hinter with ⟨u, _, hu1, hu2⟩
            exact hu2 (interior_subset_closure hu1)
          · right
            intro v hv
            rcases hcov hv with hint | hcompl
            · exact absurd ⟨v, hv, hint⟩ h1
            · exact hcompl
        rcases hG_dich with hGin | hGout
        · left
          exact fun v hv => ⟨⟨hadm v hv, sub_pos.mp (hgt1 v hv), hthr_in v hv⟩, hGin hv⟩
        · right; right
          exact Set.disjoint_left.mpr fun v hv ⟨_, hvG⟩ => hGout hv (subset_closure hvG)
      · right; right
        exact Set.disjoint_left.mpr fun v hv ⟨⟨_, hthr⟩, _⟩ => not_lt_of_gt (hthr_out v hv) (hthr i)
    · right; left
      exact fun v hv => ⟨hadm v hv, sub_neg.mp (hlt1 v hv)⟩
  · right; right
    exact Set.disjoint_left.mpr fun v hv ⟨⟨hv_adm, _⟩, _⟩ => hnot_adm v hv hv_adm

/-- Downward continuity of `paretoMeasure` onto a closed null set intersected with a finite-measure box. -/
private lemma paretoMeasure_cthickening_tendsto_zero {α : ℝ} {j : ℕ}
    {F_bdry FixedBox : Set (MarkVector j)}
    (hF_closed : IsClosed F_bdry) (hF_par0 : paretoMeasure α j F_bdry = 0)
    (hBox_meas : MeasurableSet FixedBox) (hBox_lt_top : paretoMeasure α j FixedBox < ∞) :
    Tendsto (fun d : ℕ =>
      (paretoMeasure α j (Metric.cthickening ((1 / 2 : ℝ) ^ d) F_bdry ∩ FixedBox)).toReal)
      atTop (𝓝 0) := by
  have hanti : Antitone (fun d : ℕ => Metric.cthickening ((1 / 2 : ℝ) ^ d) F_bdry ∩ FixedBox) := by
    intro d₁ d₂ hd
    exact Set.inter_subset_inter_left FixedBox
      (Metric.cthickening_mono (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) F_bdry)
  have hinter : (⋂ d : ℕ, Metric.cthickening ((1 / 2 : ℝ) ^ d) F_bdry ∩ FixedBox) =
      F_bdry ∩ FixedBox := by
    have hcl := Metric.closure_eq_iInter_cthickening' F_bdry
      (Set.range fun d : ℕ => (1 / 2 : ℝ) ^ d) (fun ε hε => by
        have h0 : Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨d, hd⟩ := (h0.eventually (gt_mem_nhds hε)).exists
        exact ⟨(1 / 2 : ℝ) ^ d, ⟨d, rfl⟩, by positivity, hd.le⟩)
    rw [hF_closed.closure_eq] at hcl
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hv
      refine ⟨?_, (hv 0).2⟩
      rw [hcl]
      simp only [Set.mem_iInter, Set.mem_range]
      rintro _ ⟨d, rfl⟩
      exact (hv d).1
    · rintro ⟨hvF, hvB⟩ d
      exact ⟨Metric.mem_cthickening_of_dist_le v v ((1 / 2 : ℝ) ^ d) F_bdry hvF (by rw [dist_self]; positivity), hvB⟩
  have hmeas_d : ∀ d : ℕ, MeasurableSet (Metric.cthickening ((1 / 2 : ℝ) ^ d) F_bdry ∩ FixedBox) := fun d =>
    Metric.isClosed_cthickening.measurableSet.inter hBox_meas
  have ht := tendsto_measure_iInter_atTop (fun d => (hmeas_d d).nullMeasurableSet) hanti
    ⟨0, ((measure_mono Set.inter_subset_right).trans_lt hBox_lt_top).ne⟩
  rw [hinter] at ht
  have hzero : paretoMeasure α j (F_bdry ∩ FixedBox) = 0 :=
    le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hF_par0) zero_le
  rw [hzero] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht

/-- Downward continuity of `paretoMeasure` for `A \ B n` when `B` is monotone and covers `A`. -/
private lemma paretoMeasure_sdiff_cover_tendsto_zero {α : ℝ} {j : ℕ}
    {A : Set (MarkVector j)} {B : ℕ → Set (MarkVector j)}
    (hA_meas : MeasurableSet A) (hA_lt_top : paretoMeasure α j A < ∞)
    (hB_meas : ∀ n, MeasurableSet (B n)) (hB_mono : Monotone B)
    (hcov : ∀ v ∈ A, ∃ n, v ∈ B n) :
    Tendsto (fun n : ℕ => (paretoMeasure α j (A \ B n)).toReal) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => A \ B n) := fun m n hmn =>
    Set.sdiff_subset_sdiff_right (hB_mono hmn)
  have hEmpty : (⋂ n : ℕ, A \ B n) = ∅ := by
    ext v; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    intro hall
    rcases hcov v (hall 0).1 with ⟨n, hn⟩
    exact (hall n).2 hn
  have ht := tendsto_measure_iInter_atTop (fun n => (hA_meas.diff (hB_meas n)).nullMeasurableSet) hanti
    ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hA_lt_top).ne⟩
  rw [hEmpty, measure_empty] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht

set_option maxHeartbeats 800000 in
/-- **Master prescribed-marks integration limit** (`paper/bounded.tex`, Subsection 3.1):
    For any `j ≥ 1`, any `δ' > 0`, and any measurable test set `G ⊆ MarkVector j` with
    null frontier, the normalized sum over ordered positive ages `n : OrderedAges j` of
    `P(wait > x, (n/x, B(-n)/x) ∈ G, ∀ i, B(-n i) > δ' (x + n i))` converges to the
    Pareto measure of `{admissibleMarks ∧ fluidDelay > 1 ∧ z_i > δ'(1 + a_i)} ∩ G`. -/
theorem prescribed_marks_sum_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s j : ℕ} {ρ α δ' : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hρ : 0 < ρ) (hρs : ρ < (s : ℝ)) (hα : 1 < α) (hδ' : 0 < δ')
    (h : QueueInput μ A B ρ) (hF : RegularServiceTail α (tail μ (B 0)))
    {G : Set (MarkVector j)} (hG_meas : MeasurableSet G)
    (hG_bdry : (volume : Measure (MarkVector j)) (frontier G) = 0) :
    Tendsto (fun x : ℝ =>
      (∑' n : OrderedAges j,
        μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ G ∧
          ∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) /
        H (tail μ (B 0)) x ^ j)
      atTop
      (𝓝 (paretoMeasure α j
        ({v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v ∧
          ∀ i : Fin j, δ' * (1 + (v i).1) < (v i).2} ∩ G)).toReal) := by
  classical
  have hs1 : 1 ≤ s := hs
  let Target : Set (MarkVector j) :=
    {v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v ∧
      ∀ i : Fin j, δ' * (1 + (v i).1) < (v i).2} ∩ G
  have hTarget_meas : MeasurableSet Target := by
    have hTarget_eq : Target = ({v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v} ∩
        {v : MarkVector j | ∀ i : Fin j, δ' * (1 + (v i).1) < (v i).2}) ∩ G := by
      ext v; simp [Target, and_assoc]
    rw [hTarget_eq]
    refine ((isOpen_admissible_fluidDelay_gt_one hs1 hρ).measurableSet.inter ?_).inter hG_meas
    have heq : {v : MarkVector j | ∀ i : Fin j, δ' * (1 + (v i).1) < (v i).2} =
        ⋂ i : Fin j, {v : MarkVector j | δ' * (1 + (v i).1) < (v i).2} := by ext v; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt (measurable_const.mul (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))))
        (measurable_snd.comp (measurable_pi_apply i))
  have hTarget_lt_top : paretoMeasure α j Target < ∞ :=
    (measure_mono (fun v hv => fun i => ⟨(hv.1.1.2 i).1, hv.1.2.2 i⟩)).trans_lt
      (paretoMeasure_above_threshold_lt_top hα hδ' j)
  -- Shorthand for the integrand P_x(n, b) and P_pi
  let P_pi : Measure (Fin j → ℝ) := Measure.pi fun _ : Fin j => μ.map (B 0)
  haveI : IsProbabilityMeasure P_pi := by
    haveI : ∀ _ : Fin j, IsProbabilityMeasure (μ.map (B 0)) := fun _ =>
      Measure.isProbabilityMeasure_map (h.measurableB 0).aemeasurable
    infer_instance
  let termProb (x : ℝ) (n : OrderedAges j) : ℝ :=
    μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
      (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ G ∧
      ∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}
  -- Obtain the two universal tail-bound constants
  obtain ⟨C_age, hC_age, hage_bound⟩ := age_tail_bound hα hδ' hF hj
  obtain ⟨C_ov, hC_ov, hov_bound⟩ := single_coord_override_bound hα hδ' hF hj
  obtain ⟨C_sum, hC_sum, hsum_all⟩ := summable_ordered_mark_prob hα hδ' h hF j
  -- Prove Metric.tendsto_atTop: for every γ > 0, eventually |normalized_sum - pareto(Target)| < γ
  rw [Metric.tendsto_atTop]
  intro γ hγ
  -- Step 1: Choose K : ℕ large enough that age tail < γ / 8 and pareto(Target \ {a ≤ K}) < γ / 8
  have hK_age_tend : Tendsto (fun K : ℕ => C_age * ((K : ℝ) + 1 / 2) ^ (-(α - 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    simpa using h1.const_mul C_age
  have hK_par_tend : Tendsto (fun K : ℕ =>
      (paretoMeasure α j (Target \ {v : MarkVector j | ∀ i, (v i).1 ≤ (K : ℝ)})).toReal) atTop (𝓝 0) :=
    paretoMeasure_sdiff_cover_tendsto_zero hTarget_meas hTarget_lt_top
      (fun K => by
        have : {v : MarkVector j | ∀ i, (v i).1 ≤ (K : ℝ)} = ⋂ i : Fin j, {v | (v i).1 ≤ (K : ℝ)} := by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le (measurable_fst.comp (measurable_pi_apply i)) measurable_const)
      (fun K₁ K₂ hK v hv i => (hv i).trans (by exact_mod_cast hK))
      (fun v _ => by
        obtain ⟨K, hK⟩ := exists_nat_ge (Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ fun i => (v i).1)
        exact ⟨K, fun i => (Finset.le_sup' (f := fun r => (v r).1) (Finset.mem_univ i)).trans hK⟩)
  obtain ⟨K, hK_pos, hK_age, hK_par⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and ((hK_age_tend.eventually (gt_mem_nhds (show 0 < γ / 8 by linarith))).and
      (hK_par_tend.eventually (gt_mem_nhds (show 0 < γ / 8 by linarith))))).exists
  -- Step 2: Choose R : ℕ large enough that size tail < γ / 8 and pareto(Target_K \ {z ≤ R}) < γ / 8
  have hR_size_tend : Tendsto (fun R : ℕ => C_ov * (K : ℝ) * (R : ℝ) ^ (-α)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < α by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul (C_ov * (K : ℝ))
  have hK_meas_set : MeasurableSet {v : MarkVector j | ∀ i, (v i).1 ≤ (K : ℝ)} := by
    have : {v : MarkVector j | ∀ i, (v i).1 ≤ (K : ℝ)} = ⋂ i : Fin j, {v | (v i).1 ≤ (K : ℝ)} := by ext v; simp
    rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le (measurable_fst.comp (measurable_pi_apply i)) measurable_const
  have hR_par_tend : Tendsto (fun R : ℕ =>
      (paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \
        {v : MarkVector j | ∀ i, (v i).2 ≤ (R : ℝ)})).toReal) atTop (𝓝 0) :=
    paretoMeasure_sdiff_cover_tendsto_zero (hTarget_meas.inter hK_meas_set)
      ((measure_mono Set.inter_subset_left).trans_lt hTarget_lt_top)
      (fun R => by
        have : {v : MarkVector j | ∀ i, (v i).2 ≤ (R : ℝ)} = ⋂ i : Fin j, {v | (v i).2 ≤ (R : ℝ)} := by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le (measurable_snd.comp (measurable_pi_apply i)) measurable_const)
      (fun R₁ R₂ hR v hv i => (hv i).trans (by exact_mod_cast hR))
      (fun v _ => by
        obtain ⟨R, hR⟩ := exists_nat_ge (Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ fun i => (v i).2)
        exact ⟨R, fun i => (Finset.le_sup' (f := fun r => (v r).2) (Finset.mem_univ i)).trans hR⟩)
  obtain ⟨R, hR_ge, hR_size, hR_par⟩ :=
    ((eventually_ge_atTop (⌈δ'⌉₊ + 2)).and ((hR_size_tend.eventually (gt_mem_nhds (show 0 < γ / 8 by linarith))).and
      (hR_par_tend.eventually (gt_mem_nhds (show 0 < γ / 8 by linarith))))).exists
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 1 ≤ R := by omega
    exact_mod_cast (show 0 < R by omega)
  have hδ_lt_R : δ' / 4 < (R : ℝ) := by
    have h1 : δ' ≤ (⌈δ'⌉₊ : ℝ) := Nat.le_ceil δ'
    have h2 : (⌈δ'⌉₊ : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast hR_ge
    linarith
  -- Step 3: Choose dyadic scale d : ℕ with step h_step = (1 / 2) ^ d
  let FixedBox : Set (MarkVector j) :=
    Set.univ.pi fun _ : Fin j => Set.Ioc (0 : ℝ) (K : ℝ) ×ˢ Set.Ioc (δ' / 4) (R : ℝ)
  have hFixedBox_meas : MeasurableSet FixedBox :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc.prod measurableSet_Ioc
  have hFixedBox_lt_top : paretoMeasure α j FixedBox < ∞ := by
    rw [paretoMeasure_box_eq (show 0 < α by linarith)
      (fun _ => (0 : ℝ)) (fun _ => (K : ℝ)) (fun _ => δ' / 4) (fun _ => (R : ℝ))
      (fun _ => Nat.cast_nonneg K) (fun _ => by linarith) (fun _ => hδ_lt_R.le)]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  let F_bdry : Set (MarkVector j) := markBoundary s j ρ δ' G
  have hF_closed : IsClosed F_bdry := isClosed_markBoundary hs1 hρ G
  have hF_vol0 : (volume : Measure (MarkVector j)) F_bdry = 0 := volume_markBoundary_zero hs1 hρ hG_bdry
  have hF_par0 : paretoMeasure α j F_bdry = 0 := paretoMeasure_eq_zero_of_volume_zero α hF_vol0
  -- As d → ∞, cthickening ((1 / 2) ^ d) F_bdry ∩ FixedBox shrinks to F_bdry ∩ FixedBox (measure 0!)
  have hd_thick_tend : Tendsto (fun d : ℕ =>
      (paretoMeasure α j (Metric.cthickening ((1 / 2 : ℝ) ^ d) F_bdry ∩ FixedBox)).toReal)
      atTop (𝓝 0) :=
    paretoMeasure_cthickening_tendsto_zero hF_closed hF_par0 hFixedBox_meas hFixedBox_lt_top
  have hd_strip_tend : Tendsto (fun d : ℕ => C_ov * ((1 / 2 : ℝ) ^ d) * δ' ^ (-α)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h0.const_mul C_ov).mul_const (δ' ^ (-α))
  have hd_par_tend : Tendsto (fun d : ℕ =>
      (paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)}) \
        {v : MarkVector j | ∀ i, ((1 / 2 : ℝ) ^ d) < (v i).1})).toReal) atTop (𝓝 0) :=
    paretoMeasure_sdiff_cover_tendsto_zero
      (hTarget_meas.inter (by
        have : {v : MarkVector j | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)} =
            ⋂ i : Fin j, ({v | (v i).1 ≤ (K : ℝ)} ∩ {v | (v i).2 ≤ (R : ℝ)}) := by ext v; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (measurableSet_le (measurable_fst.comp (measurable_pi_apply i)) measurable_const).inter
            (measurableSet_le (measurable_snd.comp (measurable_pi_apply i)) measurable_const)))
      ((measure_mono Set.inter_subset_left).trans_lt hTarget_lt_top)
      (fun d => by
        have : {v : MarkVector j | ∀ i, ((1 / 2 : ℝ) ^ d) < (v i).1} =
            ⋂ i : Fin j, {v | ((1 / 2 : ℝ) ^ d) < (v i).1} := by ext v; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply i)))
      (fun d₁ d₂ hd v hv i => (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd).trans_lt (hv i))
      (fun v hv => by
        have hpos_min : 0 < Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun i => (v i).1) := by
          rw [Finset.lt_inf'_iff]; intro i _; exact (hv.1.1.1.2 i).1
        have h0 : Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨d, hd⟩ := (h0.eventually (gt_mem_nhds hpos_min)).exists
        exact ⟨d, fun i => hd.trans_le (Finset.inf'_le (f := fun r => (v r).1) (Finset.mem_univ i))⟩)
  have hd_small_tend : Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨d, hd_small, hd_thick, hd_strip, hd_par⟩ :=
    ((hd_small_tend.eventually (gt_mem_nhds (show 0 < min (δ' / 4) 1 by positivity))).and
      ((hd_thick_tend.eventually (gt_mem_nhds (show 0 < γ / 16 by linarith))).and
        ((hd_strip_tend.eventually (gt_mem_nhds (show 0 < γ / 8 by linarith))).and
          (hd_par_tend.eventually (gt_mem_nhds (show 0 < γ / 8 by linarith)))))).exists
  -- Set dyadic grid step h_step = (1 / 2) ^ d and integer grid bounds
  set h_step : ℝ := (1 / 2 : ℝ) ^ d
  have hh_pos : 0 < h_step := by dsimp only [h_step]; positivity
  have hh_le_δ : h_step ≤ δ' / 4 := (lt_min_iff.mp hd_small).1.le
  have hh_lt_1 : h_step < 1 := (lt_min_iff.mp hd_small).2
  set M_pow : ℕ := 2 ^ d
  have hM_mul_h : (M_pow : ℝ) * h_step = 1 := by
    dsimp only [M_pow, h_step]
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  -- Active grid indices: c_a ∈ Ico 1 (K * 2^d) and c_z ∈ Ico z_min (R * 2^d) where z_min = ⌊(δ' / 2) * 2^d⌋₊
  -- Note: for c_z < z_min, (c_z + 1) * h_step ≤ z_min * h_step ≤ δ' / 2 < δ', so disjoint from {z > δ'(1+a)}!
  -- And for c_z ≥ z_min, c_z * h_step ≥ z_min * h_step > (δ' / 2) - h_step ≥ δ' / 4 > 0!
  set z_min : ℕ := ⌊(δ' / 2) * (M_pow : ℝ)⌋₊
  have hz_min_lo : δ' / 4 < (z_min : ℝ) * h_step := by
    have hfl : (δ' / 2) * (M_pow : ℝ) < (z_min : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl hh_pos
    rw [mul_assoc, hM_mul_h, mul_one, add_mul, one_mul] at hmul
    linarith
  have hz_min_hi : (z_min : ℝ) * h_step ≤ δ' / 2 := by
    have hfl : (z_min : ℝ) ≤ (δ' / 2) * (M_pow : ℝ) := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hfl hh_pos.le
    rwa [mul_assoc, hM_mul_h, mul_one] at hmul
  have hz_min_lt_R : z_min < R * M_pow := by
    have hδ_lt_R2 : δ' < (R : ℝ) := by
      have h1 : δ' ≤ (⌈δ'⌉₊ : ℝ) := Nat.le_ceil δ'
      have h2 : (⌈δ'⌉₊ : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast hR_ge
      linarith
    have h1 : (z_min : ℝ) * h_step < (R : ℝ) := hz_min_hi.trans_lt (by linarith)
    have h2 : (R : ℝ) = ((R * M_pow : ℕ) : ℝ) * h_step := by
      push_cast; rw [mul_assoc, hM_mul_h, mul_one]
    rw [h2] at h1
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hh_pos.le)
  -- Finite grid of cubes Q_c indexed by c : Fin j → ℕ × ℕ
  let coordSet : Finset (ℕ × ℕ) := (Finset.Ico 1 (K * M_pow)) ×ˢ (Finset.Ico z_min (R * M_pow))
  let Grid : Finset (Fin j → ℕ × ℕ) := Fintype.piFinset fun _ : Fin j => coordSet
  let Q (c : Fin j → ℕ × ℕ) : Set (MarkVector j) :=
    Set.univ.pi fun i =>
      Set.Ioc ((c i).1 * h_step) (((c i).1 + 1 : ℕ) * h_step) ×ˢ
      Set.Ioc ((c i).2 * h_step) (((c i).2 + 1 : ℕ) * h_step)
  let K_cl (c : Fin j → ℕ × ℕ) : Set (MarkVector j) :=
    Set.univ.pi fun i =>
      Set.Icc ((c i).1 * h_step) (((c i).1 + 1 : ℕ) * h_step) ×ˢ
      Set.Icc ((c i).2 * h_step) (((c i).2 + 1 : ℕ) * h_step)
  have hQ_sub_Kcl : ∀ c, Q c ⊆ K_cl c := fun c v hv i _ =>
    ⟨Set.Ioc_subset_Icc_self (hv i trivial).1, Set.Ioc_subset_Icc_self (hv i trivial).2⟩
  have hQ_meas : ∀ c, MeasurableSet (Q c) := fun c =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc.prod measurableSet_Ioc
  have hKcl_compact : ∀ c, IsCompact (K_cl c) := fun c =>
    isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  have hKcl_conn : ∀ c, IsConnected (K_cl c) := fun c => by
    refine ⟨⟨fun i => (((c i).1 : ℝ) * h_step, ((c i).2 : ℝ) * h_step), fun i _ => ?_⟩, ?_⟩
    · refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩ <;> push_cast <;> linarith
    · exact isPreconnected_univ_pi fun _ => isPreconnected_Icc.prod isPreconnected_Icc
  have hQ_sub_FixedBox : ∀ c ∈ Grid, Q c ⊆ FixedBox := by
    intro c hc v hv i _
    have hci : c i ∈ coordSet := (Fintype.mem_piFinset.mp hc) i
    rcases Finset.mem_product.mp hci with ⟨ha_mem, hz_mem⟩
    rcases Finset.mem_Ico.mp ha_mem with ⟨ha1, ha2⟩
    rcases Finset.mem_Ico.mp hz_mem with ⟨hz1, hz2⟩
    rcases hv i trivial with ⟨hva, hvz⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (mul_pos (by exact_mod_cast (show 0 < (c i).1 by omega)) hh_pos).trans hva.1
    · have hle : ((c i).1 + 1 : ℕ) ≤ K * M_pow := ha2
      have hmul : (((c i).1 + 1 : ℕ) : ℝ) * h_step ≤ (K : ℝ) := by
        calc (((c i).1 + 1 : ℕ) : ℝ) * h_step ≤ ((K * M_pow : ℕ) : ℝ) * h_step :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh_pos.le
          _ = (K : ℝ) := by push_cast; rw [mul_assoc, hM_mul_h, mul_one]
      exact hva.2.trans hmul
    · have hge : δ' / 4 < ((c i).2 : ℝ) * h_step :=
        hz_min_lo.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hz1) hh_pos.le)
      exact hge.trans hvz.1
    · have hle : ((c i).2 + 1 : ℕ) ≤ R * M_pow := hz2
      have hmul : (((c i).2 + 1 : ℕ) : ℝ) * h_step ≤ (R : ℝ) := by
        calc (((c i).2 + 1 : ℕ) : ℝ) * h_step ≤ ((R * M_pow : ℕ) : ℝ) * h_step :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh_pos.le
          _ = (R : ℝ) := by push_cast; rw [mul_assoc, hM_mul_h, mul_one]
      exact hvz.2.trans hmul
  have hQ_pairwise_disj : Set.PairwiseDisjoint (Grid : Set (Fin j → ℕ × ℕ)) Q := by
    intro c₁ _ c₂ _ hne
    show Disjoint (Q c₁) (Q c₂)
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have hidx : ∃ i : Fin j, c₁ i ≠ c₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hidx with ⟨i, hi⟩
    have h1 := hv1 i trivial
    have h2 := hv2 i trivial
    have hne_pair : (c₁ i).1 ≠ (c₂ i).1 ∨ (c₁ i).2 ≠ (c₂ i).2 := by
      by_contra hboth; push Not at hboth; exact hi (Prod.ext hboth.1 hboth.2)
    rcases hne_pair with hne1 | hne2
    · rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hle : ((c₁ i).1 + 1 : ℕ) ≤ (c₂ i).1 := hlt
        have hmul : (((c₁ i).1 + 1 : ℕ) : ℝ) * h_step ≤ ((c₂ i).1 : ℝ) * h_step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh_pos.le
        linarith [h1.1.2, h2.1.1]
      · have hle : ((c₂ i).1 + 1 : ℕ) ≤ (c₁ i).1 := hgt
        have hmul : (((c₂ i).1 + 1 : ℕ) : ℝ) * h_step ≤ ((c₁ i).1 : ℝ) * h_step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh_pos.le
        linarith [h2.1.2, h1.1.1]
    · rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have hle : ((c₁ i).2 + 1 : ℕ) ≤ (c₂ i).2 := hlt
        have hmul : (((c₁ i).2 + 1 : ℕ) : ℝ) * h_step ≤ ((c₂ i).2 : ℝ) * h_step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh_pos.le
        linarith [h1.2.2, h2.2.1]
      · have hle : ((c₂ i).2 + 1 : ℕ) ≤ (c₁ i).2 := hgt
        have hmul : (((c₂ i).2 + 1 : ℕ) : ℝ) * h_step ≤ ((c₁ i).2 : ℝ) * h_step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh_pos.le
        linarith [h2.2.2, h1.2.1]
  -- Every point with h_step < a_i ≤ K, δ'*(1+a_i) < z_i ≤ R lies in some Q c with c ∈ Grid!
  have hGrid_covers : ∀ v : MarkVector j,
      (∀ i, h_step < (v i).1 ∧ (v i).1 ≤ (K : ℝ) ∧ δ' * (1 + (v i).1) < (v i).2 ∧ (v i).2 ≤ (R : ℝ)) →
      ∃ c ∈ Grid, v ∈ Q c := by
    intro v hv
    let c : Fin j → ℕ × ℕ := fun i =>
      (⌈(v i).1 * (M_pow : ℝ)⌉₊ - 1, ⌈(v i).2 * (M_pow : ℝ)⌉₊ - 1)
    refine ⟨c, Fintype.mem_piFinset.mpr fun i => Finset.mem_product.mpr ⟨?_, ?_⟩, fun i _ => ?_⟩
    · rcases hv i with ⟨ha_gt, ha_le, _, _⟩
      have h1 : 1 < (v i).1 * (M_pow : ℝ) := by
        have := mul_lt_mul_of_pos_right ha_gt (show (0 : ℝ) < (M_pow : ℝ) by positivity)
        rwa [mul_comm h_step, hM_mul_h] at this
      have hceil_gt1 : 1 < ⌈(v i).1 * (M_pow : ℝ)⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
      have hceil_le : ⌈(v i).1 * (M_pow : ℝ)⌉₊ ≤ K * M_pow :=
        Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_right ha_le (by positivity))
      dsimp only [c]
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · rcases hv i with ⟨ha_gt, _, hz_gt, hz_le⟩
      have hz_gt_δ : δ' < (v i).2 := by
        have : δ' * 1 < δ' * (1 + (v i).1) := mul_lt_mul_of_pos_left (by linarith) hδ'
        linarith
      have h1 : (z_min : ℝ) + 1 < (v i).2 * (M_pow : ℝ) := by
        have hzm : ((z_min : ℝ) + 1) * h_step ≤ δ' * (3 / 4) := by
          rw [add_mul, one_mul]; linarith
        have hlt : ((z_min : ℝ) + 1) * h_step < (v i).2 := by linarith
        have hmul := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < (M_pow : ℝ) by positivity)
        rwa [mul_assoc, mul_comm h_step, hM_mul_h, mul_one] at hmul
      have hceil_gt : z_min + 1 < ⌈(v i).2 * (M_pow : ℝ)⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
      have hceil_le : ⌈(v i).2 * (M_pow : ℝ)⌉₊ ≤ R * M_pow :=
        Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_right hz_le (by positivity))
      dsimp only [c]
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · rcases hv i with ⟨ha_gt, _, hz_gt, _⟩
      have ha_pos : 0 < (v i).1 * (M_pow : ℝ) := mul_pos (hh_pos.trans ha_gt) (by positivity)
      have hz_pos : 0 < (v i).2 * (M_pow : ℝ) := mul_pos ((mul_pos hδ' (by linarith)).trans hz_gt) (by positivity)
      have hca_pos : 1 ≤ ⌈(v i).1 * (M_pow : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ha_pos).ne'
      have hcz_pos : 1 ≤ ⌈(v i).2 * (M_pow : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz_pos).ne'
      dsimp only [c]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hlt' : (⌈(v i).1 * (M_pow : ℝ)⌉₊ : ℝ) < (v i).1 * (M_pow : ℝ) + 1 :=
          Nat.ceil_lt_add_one ha_pos.le
        have hsub : ((⌈(v i).1 * (M_pow : ℝ)⌉₊ - 1 : ℕ) : ℝ) < (v i).1 * (M_pow : ℝ) := by
          rw [Nat.cast_sub hca_pos, Nat.cast_one]; linarith
        have hmul := mul_lt_mul_of_pos_right hsub hh_pos
        rwa [mul_assoc, hM_mul_h, mul_one] at hmul
      · have hle : (v i).1 * (M_pow : ℝ) ≤ (⌈(v i).1 * (M_pow : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have hadd : (⌈(v i).1 * (M_pow : ℝ)⌉₊ - 1) + 1 = ⌈(v i).1 * (M_pow : ℝ)⌉₊ := Nat.sub_add_cancel hca_pos
        rw [hadd]
        have hmul := mul_le_mul_of_nonneg_right hle hh_pos.le
        rwa [mul_assoc, hM_mul_h, mul_one] at hmul
      · have hlt' : (⌈(v i).2 * (M_pow : ℝ)⌉₊ : ℝ) < (v i).2 * (M_pow : ℝ) + 1 :=
          Nat.ceil_lt_add_one hz_pos.le
        have hsub : ((⌈(v i).2 * (M_pow : ℝ)⌉₊ - 1 : ℕ) : ℝ) < (v i).2 * (M_pow : ℝ) := by
          rw [Nat.cast_sub hcz_pos, Nat.cast_one]; linarith
        have hmul := mul_lt_mul_of_pos_right hsub hh_pos
        rwa [mul_assoc, hM_mul_h, mul_one] at hmul
      · have hle : (v i).2 * (M_pow : ℝ) ≤ (⌈(v i).2 * (M_pow : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have hadd : (⌈(v i).2 * (M_pow : ℝ)⌉₊ - 1) + 1 = ⌈(v i).2 * (M_pow : ℝ)⌉₊ := Nat.sub_add_cancel hcz_pos
        rw [hadd]
        have hmul := mul_le_mul_of_nonneg_right hle hh_pos.le
        rwa [mul_assoc, hM_mul_h, mul_one] at hmul
  -- Classify Grid into GoodIn, GoodOutFluid, GoodOutDisj, Bdry!
  let GoodIn : Finset (Fin j → ℕ × ℕ) := Grid.filter fun c =>
    K_cl c ⊆ {v | admissibleMarks v ∧ 1 < fluidDelay s ρ v ∧ ∀ i, δ' * (1 + (v i).1) < (v i).2} ∩ interior G
  let GoodOutFluid : Finset (Fin j → ℕ × ℕ) := Grid.filter fun c =>
    K_cl c ⊆ {v | admissibleMarks v ∧ fluidDelay s ρ v < 1}
  let Bdry : Finset (Fin j → ℕ × ℕ) := Grid.filter fun c => ¬ Disjoint (K_cl c) F_bdry
  -- Every boundary cube Q c (c ∈ Bdry) sits inside cthickening h_step F_bdry ∩ FixedBox!
  have hBdry_sub : (⋃ c ∈ Bdry, Q c) ⊆ Metric.cthickening h_step F_bdry ∩ FixedBox := by
    intro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨c, hcB, hvQ⟩
    have hcG : c ∈ Grid := (Finset.mem_filter.mp hcB).1
    have hnot_disj : ¬ Disjoint (K_cl c) F_bdry := (Finset.mem_filter.mp hcB).2
    refine ⟨?_, hQ_sub_FixedBox c hcG hvQ⟩
    have hex : ∃ u, u ∈ K_cl c ∧ u ∈ F_bdry := by
      by_contra hno; push Not at hno; exact hnot_disj (Set.disjoint_left.mpr hno)
    rcases hex with ⟨u, huK, huF⟩
    refine Metric.mem_cthickening_of_dist_le v u h_step F_bdry huF ?_
    rw [dist_pi_le_iff hh_pos.le]
    intro i
    rw [Prod.dist_eq, max_le_iff]
    have hvK := hQ_sub_Kcl c hvQ i trivial
    have huKi := huK i trivial
    constructor
    · rw [Real.dist_eq, abs_le]
      have hstep_eq : (((c i).1 + 1 : ℕ) : ℝ) * h_step - ((c i).1 : ℝ) * h_step = h_step := by
        push_cast; ring
      constructor <;> linarith [hvK.1.1, hvK.1.2, huKi.1.1, huKi.1.2]
    · rw [Real.dist_eq, abs_le]
      have hstep_eq : (((c i).2 + 1 : ℕ) : ℝ) * h_step - ((c i).2 : ℝ) * h_step = h_step := by
        push_cast; ring
      constructor <;> linarith [hvK.2.1, hvK.2.2, huKi.2.1, huKi.2.2]
  have hBdry_par_lt : (∑ c ∈ Bdry, (paretoMeasure α j (Q c)).toReal) < γ / 16 := by
    have hsum_eq : (∑ c ∈ Bdry, paretoMeasure α j (Q c)) = paretoMeasure α j (⋃ c ∈ Bdry, Q c) :=
      (measure_biUnion_finset (hQ_pairwise_disj.subset (Finset.filter_subset _ _))
        (fun c _ => hQ_meas c)).symm
    have hle : paretoMeasure α j (⋃ c ∈ Bdry, Q c) ≤
        paretoMeasure α j (Metric.cthickening h_step F_bdry ∩ FixedBox) := measure_mono hBdry_sub
    have hfin : paretoMeasure α j (Metric.cthickening h_step F_bdry ∩ FixedBox) ≠ ∞ :=
      ((measure_mono Set.inter_subset_right).trans_lt hFixedBox_lt_top).ne
    rw [← ENNReal.toReal_sum (fun c hc => ((measure_mono (hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne),
      hsum_eq]
    exact (ENNReal.toReal_mono hfin hle).trans_lt hd_thick
  -- Choose ε > 0 so ε * (paretoMeasure(FixedBox).toReal + 1) < γ / 16
  set ε : ℝ := (γ / 16) / ((paretoMeasure α j FixedBox).toReal + 2)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have : 0 ≤ (paretoMeasure α j FixedBox).toReal := ENNReal.toReal_nonneg
    positivity
  have hε_mul_Fixed : ε * ((paretoMeasure α j FixedBox).toReal + 1) < γ / 16 := by
    dsimp only [ε]
    have hden : 0 < (paretoMeasure α j FixedBox).toReal + 2 := by
      have : 0 ≤ (paretoMeasure α j FixedBox).toReal := ENNReal.toReal_nonneg; linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  -- Compact uniform bounds on K_in = ⋃ c ∈ GoodIn, K_cl c and K_out = ⋃ c ∈ GoodOutFluid, K_cl c
  have hK_in_comp : IsCompact (⋃ c ∈ GoodIn, K_cl c) :=
    GoodIn.isCompact_biUnion fun c _ => hKcl_compact c
  have hK_in_sub : (⋃ c ∈ GoodIn, K_cl c) ⊆ {v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v} := by
    intro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨c, hc, hvK⟩
    have h1 := (Finset.mem_filter.mp hc).2 hvK
    exact ⟨h1.1.1, h1.1.2.1⟩
  have hK_out_comp : IsCompact (⋃ c ∈ GoodOutFluid, K_cl c) :=
    GoodOutFluid.isCompact_biUnion fun c _ => hKcl_compact c
  have hK_out_sub : (⋃ c ∈ GoodOutFluid, K_cl c) ⊆ {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v < 1} := by
    intro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨c, hc, hvK⟩
    exact (Finset.mem_filter.mp hc).2 hvK
  have hunif_in := pinned_delay_uniform_gt_one hs hj hρ hρs hα h hF hK_in_comp hK_in_sub hε_pos
  have hunif_out := pinned_delay_uniform_lt_one hs hj hρ hρs hα h hF hK_out_comp hK_out_sub hε_pos
  -- Discrete box convergence simultaneously for every c ∈ Grid!
  let discBox (c : Fin j → ℕ × ℕ) (x : ℝ) : ℝ :=
    (∏ i : Fin j, ((Finset.Ioc ⌊((c i).1 : ℝ) * h_step * x⌋₊ ⌊(((c i).1 + 1 : ℕ) : ℝ) * h_step * x⌋₊).card : ℝ)) *
      P_pi.real (Set.univ.pi fun i => Set.Ioc (((c i).2 : ℝ) * h_step * x) ((((c i).2 + 1 : ℕ) : ℝ) * h_step * x))
  have hGrid_tend : ∀ c ∈ Grid,
      Tendsto (fun x : ℝ => discBox c x / H (tail μ (B 0)) x ^ j)
        atTop (𝓝 (paretoMeasure α j (Q c)).toReal) := by
    intro c hc
    have hci : ∀ i, c i ∈ coordSet := Fintype.mem_piFinset.mp hc
    exact discrete_box_tendsto_paretoMeasure (show 0 < α by linarith) (h.measurableB 0) hF
      (fun i => ((c i).1 : ℝ) * h_step) (fun i => (((c i).1 + 1 : ℕ) : ℝ) * h_step)
      (fun i => ((c i).2 : ℝ) * h_step) (fun i => (((c i).2 + 1 : ℕ) : ℝ) * h_step)
      (fun i => by positivity)
      (fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (c i).1) hh_pos.le)
      (fun i => by
        have hz1 := (Finset.mem_Ico.mp (Finset.mem_product.mp (hci i)).2).1
        exact (show (0 : ℝ) < δ' / 4 by linarith).trans
          (hz_min_lo.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hz1) hh_pos.le)))
      (fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (c i).2) hh_pos.le)
  -- Sum over any sub-finset of Grid converges!
  have hGoodIn_tend : Tendsto (fun x : ℝ => (∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j)
      atTop (𝓝 (∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finsetSum GoodIn fun c hc => hGrid_tend c (Finset.mem_filter.mp hc).1
  have hGoodOut_tend : Tendsto (fun x : ℝ => (∑ c ∈ GoodOutFluid, discBox c x) / H (tail μ (B 0)) x ^ j)
      atTop (𝓝 (∑ c ∈ GoodOutFluid, (paretoMeasure α j (Q c)).toReal)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finsetSum GoodOutFluid fun c hc => hGrid_tend c (Finset.mem_filter.mp hc).1
  have hBdry_tend : Tendsto (fun x : ℝ => (∑ c ∈ Bdry, discBox c x) / H (tail μ (B 0)) x ^ j)
      atTop (𝓝 (∑ c ∈ Bdry, (paretoMeasure α j (Q c)).toReal)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finsetSum Bdry fun c hc => hGrid_tend c (Finset.mem_filter.mp hc).1
  -- Assemble all eventually-true conditions on x → ∞!
  have hev_all : ∀ᶠ x in atTop,
      0 < x ∧
      0 < H (tail μ (B 0)) x ∧
      Summable (fun n : Fin j → ℕ => ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n i + 1 : ℕ) : ℝ)))) ∧
      (∑' n : {n : Fin j → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
        ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((n.1 i + 1 : ℕ) : ℝ)))) / H (tail μ (B 0)) x ^ j ≤
          C_age * ((K : ℝ) + 1 / 2) ^ (-(α - 1)) ∧
      (∑ i₀ : Fin j,
        ∑ n ∈ Fintype.piFinset (fun i : Fin j =>
            if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
          (tail μ (B 0) ((R : ℝ) * x)) *
            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n i : ℝ)))) / H (tail μ (B 0)) x ^ j ≤
          C_ov * (K : ℝ) * (R : ℝ) ^ (-α) ∧
      (∑ i₀ : Fin j,
        ∑ n ∈ Fintype.piFinset (fun i : Fin j =>
            if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
          (tail μ (B 0) (δ' * x)) *
            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n i : ℝ)))) / H (tail μ (B 0)) x ^ j ≤
          C_ov * h_step * δ' ^ (-α) ∧
      (∀ (n : Fin j → ℕ) (b : Fin j → ℝ),
        (fun i : Fin j => ((n i : ℝ) / x, b i / x)) ∈ (⋃ c ∈ GoodIn, K_cl c) →
        1 - ε ≤ μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0}) ∧
      (∀ (n : Fin j → ℕ) (b : Fin j → ℝ),
        (fun i : Fin j => ((n i : ℝ) / x, b i / x)) ∈ (⋃ c ∈ GoodOutFluid, K_cl c) →
        μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0} ≤ ε) ∧
      |(∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j -
        ∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal| < γ / 16 ∧
      (∑ c ∈ GoodOutFluid, discBox c x) / H (tail μ (B 0)) x ^ j <
        (paretoMeasure α j FixedBox).toReal + 1 ∧
      (∑ c ∈ Bdry, discBox c x) / H (tail μ (B 0)) x ^ j < γ / 16 := by
    have hOut_par_le : (∑ c ∈ GoodOutFluid, (paretoMeasure α j (Q c)).toReal) ≤ (paretoMeasure α j FixedBox).toReal := by
      have hsum_eq : (∑ c ∈ GoodOutFluid, paretoMeasure α j (Q c)) = paretoMeasure α j (⋃ c ∈ GoodOutFluid, Q c) :=
        (measure_biUnion_finset (hQ_pairwise_disj.subset (Finset.filter_subset _ _))
          (fun c _ => hQ_meas c)).symm
      rw [← ENNReal.toReal_sum (fun c hc => ((measure_mono (hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne),
        hsum_eq]
      refine ENNReal.toReal_mono hFixedBox_lt_top.ne (measure_mono ?_)
      intro v hv
      rcases Set.mem_iUnion₂.mp hv with ⟨c, hc, hvQ⟩
      exact hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1 hvQ
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hsum_all,
      hage_bound K,
      hov_bound (K : ℝ) (R : ℝ) (by exact_mod_cast (show 0 < K by omega)) hR_pos,
      hov_bound h_step δ' hh_pos hδ',
      hunif_in, hunif_out,
      hGoodIn_tend.eventually (Metric.ball_mem_nhds _ (show 0 < γ / 16 by linarith)),
      hGoodOut_tend.eventually (gt_mem_nhds
        (show ∑ c ∈ GoodOutFluid, (paretoMeasure α j (Q c)).toReal < (paretoMeasure α j FixedBox).toReal + 1 by linarith)),
      hBdry_tend.eventually (gt_mem_nhds hBdry_par_lt)] with
        x hx hFx hsum_x hage_x hsize_x hstrip_x hin_x hout_x hGoodIn_x hGoodOut_x hBdry_x
    exact ⟨hx, mul_pos hx hFx, hsum_x.2.2, hage_x, hsize_x ⌊(K : ℝ) * x⌋₊, hstrip_x ⌊(K : ℝ) * x⌋₊,
      hin_x, hout_x, by simpa [Metric.mem_ball, Real.dist_eq] using hGoodIn_x, hGoodOut_x, hBdry_x⟩
  rcases Filter.eventually_atTop.mp hev_all with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun x hx_ge => ?_⟩
  rcases hX₀ x hx_ge with ⟨hx, hHx, hsum_real, hage_x, hsize_x, hstrip_x, hin_x, hout_x,
    hGoodIn_x, hGoodOut_x, hBdry_x⟩
  -- Basic facts for this fixed x:
  -- 1. Each termProb x n equals ∫ b, U(n).indicator P_x(n, b) ∂P_pi and is ≤ ∏ i, F(δ' (x + n i))
  let U (n : OrderedAges j) : Set (Fin j → ℝ) :=
    {b | (fun i => ((n.1 i : ℝ) / x, b i / x)) ∈ G ∧ ∀ i, δ' * (x + (n.1 i : ℝ)) < b i}
  have hU_meas : ∀ n : OrderedAges j, MeasurableSet (U n) := fun n => by
    refine (hG_meas.preimage (measurable_pi_lambda _ fun i =>
      measurable_const.prodMk ((measurable_pi_apply i).div_const x))).inter ?_
    change MeasurableSet {b : Fin j → ℝ | ∀ i, δ' * (x + (n.1 i : ℝ)) < b i}
    have : {b : Fin j → ℝ | ∀ i, δ' * (x + (n.1 i : ℝ)) < b i} =
        ⋂ i : Fin j, {b : Fin j → ℝ | δ' * (x + (n.1 i : ℝ)) < b i} := by ext b; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hterm_eq_int : ∀ n : OrderedAges j,
      termProb x n = ∫ b : Fin j → ℝ,
        (U n).indicator (fun b => μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0}) b
        ∂P_pi := fun n =>
    pinned_event_measure_eq_integral hs hρs h hj n.2.1 hx.le (hU_meas n)
  have hPx_meas : ∀ n : OrderedAges j,
      Measurable (fun b : Fin j → ℝ => μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0}) := by
    intro n
    have hY := measurable_restData h s hj n.1
    have hS : MeasurableSet {p : (Fin j → ℝ) × RestSpace s (n.1 ⟨0, hj⟩) |
        x < (runWithPins s hj n.1 p.1 p.2).headD 0} :=
      measurableSet_lt measurable_const (measurable_runWithPins_headD s hj n.1)
    have h1 : Measurable (fun b : Fin j → ℝ =>
        (μ.map (restData s hj n.1 A B)) (Prod.mk b ⁻¹' {p | x < (runWithPins s hj n.1 p.1 p.2).headD 0})) :=
      measurable_measure_prodMk_left hS
    have heq : ∀ b, μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0} =
        ((μ.map (restData s hj n.1 A B)) (Prod.mk b ⁻¹' {p | x < (runWithPins s hj n.1 p.1 p.2).headD 0})).toReal := fun b => by
      have hsec_meas : MeasurableSet (Prod.mk b ⁻¹' {p : (Fin j → ℝ) × RestSpace s (n.1 ⟨0, hj⟩) |
          x < (runWithPins s hj n.1 p.1 p.2).headD 0}) :=
        hS.preimage (measurable_const.prodMk measurable_id)
      rw [measureReal_def, Measure.map_apply hY hsec_meas]
      rfl
    simp_rw [heq]
    exact h1.ennreal_toReal
  have hPx_nn : ∀ (n : OrderedAges j) (b : Fin j → ℝ),
      0 ≤ μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0} := fun _ _ => measureReal_nonneg
  have hPx_le1 : ∀ (n : OrderedAges j) (b : Fin j → ℝ),
      μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0} ≤ 1 := fun _ _ => by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
  have hterm_le_prod : ∀ n : OrderedAges j,
      termProb x n ≤ ∏ i : Fin j, tail μ (B 0) (δ' * (x + (n.1 i : ℝ))) := by
    intro n
    rw [hterm_eq_int n]
    have hbox_meas : MeasurableSet (Set.univ.pi fun i : Fin j => Set.Ioi (δ' * (x + (n.1 i : ℝ)))) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioi
    have hsub : U n ⊆ Set.univ.pi fun i : Fin j => Set.Ioi (δ' * (x + (n.1 i : ℝ))) :=
      fun b hb i _ => hb.2 i
    have hle_int : ∫ b, (U n).indicator (fun b => μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0}) b ∂P_pi ≤
        ∫ b, (Set.univ.pi fun i : Fin j => Set.Ioi (δ' * (x + (n.1 i : ℝ)))).indicator (fun _ => (1 : ℝ)) b ∂P_pi := by
      refine integral_mono_of_nonneg (ae_of_all _ fun b => Set.indicator_nonneg (fun _ _ => hPx_nn n b) _) ?_ ?_
      · exact (integrable_const (1 : ℝ)).indicator hbox_meas
      · refine ae_of_all _ fun b => ?_
        by_cases hb : b ∈ U n
        · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hsub hb)]; exact hPx_le1 n b
        · rw [Set.indicator_of_notMem hb]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    refine hle_int.trans_eq ?_
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) hbox_meas, smul_eq_mul, mul_one,
      measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply (h.measurableB 0) measurableSet_Ioi]; rfl
  -- Summability of termProb x over OrderedAges j!
  have hterm_summable : Summable (termProb x) := by
    let f_inj : OrderedAges j → (Fin j → ℕ) := fun n i => n.1 i - 1
    have hf_inj : Function.Injective f_inj := by
      intro n₁ n₂ heq
      refine Subtype.ext (funext fun i => ?_)
      have h1 := n₁.2.2 i; have h2 := n₂.2.2 i
      have hi := congrFun heq i
      dsimp only [f_inj] at hi; omega
    have hdom_sum : Summable (fun n : OrderedAges j =>
        ∏ i : Fin j, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) := by
      have hcomp := hsum_real.comp_injective hf_inj
      refine hcomp.congr fun n => Finset.prod_congr rfl fun i _ => ?_
      have hi : n.1 i - 1 + 1 = n.1 i := Nat.sub_add_cancel (n.2.2 i)
      simp only [f_inj, hi]
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hterm_le_prod hdom_sum
  -- Helper: age-cube membership ↔ Finset.Ioc membership
  let ageBox (c : Fin j → ℕ × ℕ) : Finset (Fin j → ℕ) :=
    Fintype.piFinset fun i => Finset.Ioc ⌊((c i).1 : ℝ) * h_step * x⌋₊ ⌊(((c i).1 + 1 : ℕ) : ℝ) * h_step * x⌋₊
  let sizeBox (c : Fin j → ℕ × ℕ) : Set (Fin j → ℝ) :=
    Set.univ.pi fun i => Set.Ioc (((c i).2 : ℝ) * h_step * x) ((((c i).2 + 1 : ℕ) : ℝ) * h_step * x)
  have hsizeBox_meas : ∀ c, MeasurableSet (sizeBox c) := fun c =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hmem_ageBox_iff : ∀ c (n : Fin j → ℕ),
      n ∈ ageBox c ↔ ∀ i : Fin j, ((c i).1 : ℝ) * h_step < (n i : ℝ) / x ∧ (n i : ℝ) / x ≤ (((c i).1 + 1 : ℕ) : ℝ) * h_step := by
    intro c n
    simp only [ageBox, Fintype.mem_piFinset, Finset.mem_Ioc]
    refine forall_congr' fun i => ?_
    rw [lt_div_iff₀ hx, div_le_iff₀ hx]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(Nat.floor_lt (by positivity)).mp h1,
        (Nat.le_floor_iff (by positivity)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(Nat.floor_lt (by positivity)).mpr h1,
        (Nat.le_floor_iff (by positivity)).mpr h2⟩
  have hmem_sizeBox_iff : ∀ c (b : Fin j → ℝ),
      b ∈ sizeBox c ↔ ∀ i : Fin j, ((c i).2 : ℝ) * h_step < b i / x ∧ b i / x ≤ (((c i).2 + 1 : ℕ) : ℝ) * h_step := by
    intro c b
    simp only [sizeBox, Set.mem_univ_pi, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    rw [lt_div_iff₀ hx, div_le_iff₀ hx]
  have hdiscBox_eq : ∀ c,
      discBox c x = ∑ _n ∈ ageBox c, P_pi.real (sizeBox c) := by
    intro c
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    dsimp only [discBox, ageBox, sizeBox]
    push_cast; rfl
  -- **LOWER BOUND**: Sum over GoodIn cubes!
  have hlower_bound :
      (paretoMeasure α j Target).toReal - γ <
        (∑' n : OrderedAges j, termProb x n) / H (tail μ (B 0)) x ^ j := by
    -- Every c ∈ GoodIn and n ∈ ageBox c satisfies StrictAnti n ∧ ∀ i, 1 ≤ n i, and sizeBox c ⊆ U n!
    -- Moreover, as c ranges over GoodIn and n over ageBox c, pairs (n, sizeBox c) are disjoint in (n, b)!
    -- So ∑ n ∈ GoodIn_ages, termProb x n ≥ (1 - ε) * ∑ c ∈ GoodIn, discBox c x!
    let GoodInAges : Finset (OrderedAges j) :=
      (GoodIn.biUnion ageBox).attach.filterMap
        (fun p => if hp : StrictAnti p.1 ∧ ∀ i, 1 ≤ p.1 i then some ⟨p.1, hp⟩ else none)
        (fun p₁ p₂ b h1 h2 => by
          by_cases hp₁ : StrictAnti p₁.1 ∧ ∀ i, 1 ≤ p₁.1 i
          · by_cases hp₂ : StrictAnti p₂.1 ∧ ∀ i, 1 ≤ p₂.1 i
            · rw [dif_pos hp₁] at h1; rw [dif_pos hp₂] at h2
              have hval : (⟨p₁.1, hp₁⟩ : OrderedAges j) = ⟨p₂.1, hp₂⟩ := Option.some.inj (h1.trans h2.symm)
              exact Subtype.ext (congrArg (Subtype.val : OrderedAges j → (Fin j → ℕ)) hval)
            · rw [dif_neg hp₂] at h2; cases h2
          · rw [dif_neg hp₁] at h1; cases h1)
    have hage_in_GoodIn : ∀ c ∈ GoodIn, ∀ n ∈ ageBox c,
        ∃ hn : StrictAnti n ∧ ∀ i, 1 ≤ n i, ⟨n, hn⟩ ∈ GoodInAges := by
      intro c hc n hn
      have hc_sub := (Finset.mem_filter.mp hc).2
      -- Pick any b ∈ sizeBox c (e.g. midpoint) to get a point v ∈ Q c ⊆ K_cl c ⊆ {admissibleMarks}!
      let v0 : MarkVector j := fun i => ((n i : ℝ) / x, ((((c i).2 : ℝ) + 1 / 2) * h_step))
      have hv0_Q : v0 ∈ Q c := by
        intro i _
        refine ⟨(hmem_ageBox_iff c n).mp hn i, ?_, ?_⟩
        · dsimp only [v0]; linarith
        · dsimp only [v0]; push_cast; linarith
      have hv0_adm : admissibleMarks v0 := (hc_sub (hQ_sub_Kcl c hv0_Q)).1.1
      have hstrict : StrictAnti n := fun i₁ i₂ hlt => by
        have h1 : (n i₂ : ℝ) / x < (n i₁ : ℝ) / x := hv0_adm.1 hlt
        exact_mod_cast (div_lt_div_iff_of_pos_right hx).mp h1
      have hpos : ∀ i, 1 ≤ n i := fun i => by
        have h1 : 0 < (n i : ℝ) / x := (hv0_adm.2 i).1
        have h2 : (0 : ℝ) < (n i : ℝ) := (div_pos_iff_of_pos_right hx).mp h1
        exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h2.ne')
      refine ⟨⟨hstrict, hpos⟩, ?_⟩
      rw [Finset.mem_filterMap]
      refine ⟨⟨n, Finset.mem_biUnion.mpr ⟨c, hc, hn⟩⟩, Finset.mem_attach _ _, ?_⟩
      rw [dif_pos ⟨hstrict, hpos⟩]
    have htsum_ge_fin : ∑ n ∈ GoodInAges, termProb x n ≤ ∑' n : OrderedAges j, termProb x n :=
      hterm_summable.sum_le_tsum GoodInAges fun _ _ => measureReal_nonneg
    -- For each n ∈ GoodInAges, restrict the integral over b to ⋃ c ∈ GoodIn with n ∈ ageBox c, sizeBox c!
    have hterm_ge_cubes : ∀ n ∈ GoodInAges,
        (1 - ε) * (∑ c ∈ GoodIn.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) ≤ termProb x n := by
      intro n _
      let C_n := GoodIn.filter (fun c => n.1 ∈ ageBox c)
      -- All sizeBox c for c ∈ C_n are pairwise disjoint and contained in U n!
      have hdisj_b : Set.PairwiseDisjoint (C_n : Set (Fin j → ℕ × ℕ)) sizeBox := by
        intro c₁ hc₁ c₂ hc₂ hne
        show Disjoint (sizeBox c₁) (sizeBox c₂)
        rw [Set.disjoint_left]
        intro b hb1 hb2
        have hn1 := (Finset.mem_filter.mp hc₁).2
        have hn2 := (Finset.mem_filter.mp hc₂).2
        have hv1 : (fun i => ((n.1 i : ℝ) / x, b i / x)) ∈ Q c₁ := fun i _ =>
          ⟨(hmem_ageBox_iff c₁ n.1).mp hn1 i, (hmem_sizeBox_iff c₁ b).mp hb1 i⟩
        have hv2 : (fun i => ((n.1 i : ℝ) / x, b i / x)) ∈ Q c₂ := fun i _ =>
          ⟨(hmem_ageBox_iff c₂ n.1).mp hn2 i, (hmem_sizeBox_iff c₂ b).mp hb2 i⟩
        exact Set.disjoint_left.mp (hQ_pairwise_disj
          (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1 hne) hv1 hv2
      have hsub_U : ∀ c ∈ C_n, sizeBox c ⊆ U n := by
        intro c hc b hb
        have hcIn : c ∈ GoodIn := (Finset.mem_filter.mp hc).1
        have hn_in : n.1 ∈ ageBox c := (Finset.mem_filter.mp hc).2
        have hvQ : (fun i => ((n.1 i : ℝ) / x, b i / x)) ∈ Q c := fun i _ =>
          ⟨(hmem_ageBox_iff c n.1).mp hn_in i, (hmem_sizeBox_iff c b).mp hb i⟩
        have hv_in := (Finset.mem_filter.mp hcIn).2 (hQ_sub_Kcl c hvQ)
        refine ⟨interior_subset hv_in.2, fun i => ?_⟩
        have hlt := hv_in.1.2.2 i
        have hmul := mul_lt_mul_of_pos_right hlt hx
        rw [div_mul_cancel₀ _ hx.ne'] at hmul
        have hrew : δ' * (1 + (n.1 i : ℝ) / x) * x = δ' * (x + (n.1 i : ℝ)) := by
          field_simp [hx.ne']
        rwa [hrew] at hmul
      have hPx_ge : ∀ c ∈ C_n, ∀ b ∈ sizeBox c,
          1 - ε ≤ μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0} := by
        intro c hc b hb
        have hcIn : c ∈ GoodIn := (Finset.mem_filter.mp hc).1
        have hn_in : n.1 ∈ ageBox c := (Finset.mem_filter.mp hc).2
        have hvQ : (fun i => ((n.1 i : ℝ) / x, b i / x)) ∈ Q c := fun i _ =>
          ⟨(hmem_ageBox_iff c n.1).mp hn_in i, (hmem_sizeBox_iff c b).mp hb i⟩
        exact hin_x n.1 b (Set.mem_iUnion₂.mpr ⟨c, hcIn, hQ_sub_Kcl c hvQ⟩)
      rw [hterm_eq_int n]
      let S_n : Set (Fin j → ℝ) := ⋃ c ∈ C_n, sizeBox c
      have hS_n_meas : MeasurableSet S_n := C_n.measurableSet_biUnion fun c _ => hsizeBox_meas c
      have hS_n_sub : S_n ⊆ U n := Set.iUnion₂_subset hsub_U
      have hmeas_int : Integrable ((U n).indicator (fun b =>
          μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0})) P_pi :=
        Integrable.of_bound ((hPx_meas n).indicator (hU_meas n)).aestronglyMeasurable 1
          (ae_of_all _ fun b => by
            by_cases hb : b ∈ U n
            · rw [Set.indicator_of_mem hb, Real.norm_eq_abs, abs_of_nonneg (hPx_nn n b)]; exact hPx_le1 n b
            · rw [Set.indicator_of_notMem hb, norm_zero]; exact zero_le_one)
      have hle_int : ∫ b, S_n.indicator (fun _ => (1 - ε : ℝ)) b ∂P_pi ≤
          ∫ b, (U n).indicator (fun b => μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0}) b ∂P_pi := by
        refine integral_mono ((integrable_const (1 - ε)).indicator hS_n_meas) hmeas_int fun b => ?_
        by_cases hb : b ∈ S_n
        · rcases Set.mem_iUnion₂.mp hb with ⟨c, hc, hbc⟩
          rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hS_n_sub hb)]
          exact hPx_ge c hc b hbc
        · rw [Set.indicator_of_notMem hb]
          exact Set.indicator_nonneg (fun _ _ => hPx_nn n b) _
      refine le_trans ?_ hle_int
      rw [MeasureTheory.integral_indicator_const (1 - ε) hS_n_meas, smul_eq_mul, mul_comm,
        measureReal_def, measure_biUnion_finset hdisj_b (fun c _ => hsizeBox_meas c),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top P_pi _)]
      rfl
    have hsum_swap : ∑ n ∈ GoodInAges, ∑ c ∈ GoodIn.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c) =
        ∑ c ∈ GoodIn, discBox c x := by
      simp_rw [hdiscBox_eq]
      -- Swap double sum using indicator
      have h1 : ∀ n ∈ GoodInAges,
          ∑ c ∈ GoodIn.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c) =
          ∑ c ∈ GoodIn, if n.1 ∈ ageBox c then P_pi.real (sizeBox c) else 0 := fun _ _ =>
        Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun n => n.1)
        (fun n => if hn : StrictAnti n ∧ ∀ i, 1 ≤ n i then ⟨n, hn⟩ else ⟨fun i => j - i.val, by
          refine ⟨fun i₁ i₂ hlt => ?_, fun i => ?_⟩
          · have h1 : i₁.val < j := i₁.isLt; have h2 : i₂.val < j := i₂.isLt
            have h3 : i₁.val < i₂.val := hlt
            show j - i₂.val < j - i₁.val; omega
          · have h1 : i.val < j := i.isLt; show 1 ≤ j - i.val; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro n hn; exact (Finset.mem_filter.mp hn).2
      · intro n hn
        rcases hage_in_GoodIn c hc n hn with ⟨hvalid, hmem⟩
        rw [dif_pos hvalid]
        exact Finset.mem_filter.mpr ⟨hmem, hn⟩
      · intro n _; rw [dif_pos n.2]; rfl
      · intro n hn
        rcases hage_in_GoodIn c hc n hn with ⟨hvalid, _⟩
        rw [dif_pos hvalid]
      · intro _ _; rfl
    have hlow_raw : (1 - ε) * ((∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j) ≤
        (∑' n : OrderedAges j, termProb x n) / H (tail μ (B 0)) x ^ j := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (pow_pos hHx j).le
      rw [← hsum_swap, Finset.mul_sum]
      exact (Finset.sum_le_sum fun n hn => hterm_ge_cubes n hn).trans htsum_ge_fin
    -- Compare ∑ c ∈ GoodIn, paretoMeasure(Q c) with paretoMeasure(Target)!
    have hGoodIn_par_ge : (paretoMeasure α j Target).toReal - (7 * γ / 16) <
        ∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal := by
      -- Target ⊆ (Target \ {a ≤ K}) ∪ (Target_K \ {z ≤ R}) ∪ (Target_KR \ {a > h_step})
      --         ∪ (⋃ c ∈ Bdry, Q c) ∪ (⋃ c ∈ GoodIn, Q c) ∪ F_bdry!
      have hcov_Target : Target ⊆
          (Target \ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) ∪
          ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \ {v | ∀ i, (v i).2 ≤ (R : ℝ)}) ∪
          ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)}) \ {v | ∀ i, h_step < (v i).1}) ∪
          (⋃ c ∈ Bdry, Q c) ∪
          (⋃ c ∈ GoodIn, Q c) := by
        intro v hv
        by_cases hK : ∀ i, (v i).1 ≤ (K : ℝ)
        · by_cases hR : ∀ i, (v i).2 ≤ (R : ℝ)
          · by_cases hst : ∀ i, h_step < (v i).1
            · rcases hGrid_covers v (fun i => ⟨hst i, hK i, hv.1.2.2 i, hR i⟩) with ⟨c, hcG, hvQ⟩
              by_cases hdisj : Disjoint (K_cl c) F_bdry
              · right
                refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcG, ?_⟩, hvQ⟩
                rcases cube_trichotomy_of_disjoint_boundary hs1 hρ (hKcl_conn c) hdisj with hIn | hOut | hDisj
                · exact hIn
                · have := (hOut (hQ_sub_Kcl c hvQ)).2; linarith [hv.1.2.1]
                · exact absurd ⟨⟨hv.1.1, hv.1.2.2⟩, hv.2⟩ (Set.disjoint_left.mp hDisj (hQ_sub_Kcl c hvQ))
              · left; right
                exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcG, hdisj⟩, hvQ⟩
            · left; left; right; exact ⟨⟨hv, fun i => ⟨hK i, hR i⟩⟩, hst⟩
          · left; left; left; right; exact ⟨⟨hv, hK⟩, hR⟩
        · left; left; left; left; exact ⟨hv, hK⟩
      let S1 := Target \ {v | ∀ i, (v i).1 ≤ (K : ℝ)}
      let S2 := (Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \ {v | ∀ i, (v i).2 ≤ (R : ℝ)}
      let S3 := (Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)}) \ {v | ∀ i, h_step < (v i).1}
      let S4 := ⋃ c ∈ Bdry, Q c
      let S5 := ⋃ c ∈ GoodIn, Q c
      have hmeas_le : paretoMeasure α j Target ≤ paretoMeasure α j ((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) :=
        measure_mono hcov_Target
      have h1 := measure_union_le (μ := paretoMeasure α j) (((S1 ∪ S2) ∪ S3) ∪ S4) S5
      have h2 := measure_union_le (μ := paretoMeasure α j) ((S1 ∪ S2) ∪ S3) S4
      have h3 := measure_union_le (μ := paretoMeasure α j) (S1 ∪ S2) S3
      have h4 := measure_union_le (μ := paretoMeasure α j) S1 S2
      have hsum_enn : paretoMeasure α j Target ≤
          paretoMeasure α j S1 + paretoMeasure α j S2 + paretoMeasure α j S3 +
          paretoMeasure α j S4 + paretoMeasure α j S5 :=
        hmeas_le.trans (h1.trans (add_le_add (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl)) le_rfl)) le_rfl))
      have hf1 : paretoMeasure α j (Target \ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) ≠ ∞ :=
        ((measure_mono Set.sdiff_subset).trans_lt hTarget_lt_top).ne
      have hf2 : paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \ {v | ∀ i, (v i).2 ≤ (R : ℝ)}) ≠ ∞ :=
        ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)).trans_lt hTarget_lt_top).ne
      have hf3 : paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)}) \ {v | ∀ i, h_step < (v i).1}) ≠ ∞ :=
        ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)).trans_lt hTarget_lt_top).ne
      have hf4 : paretoMeasure α j (⋃ c ∈ Bdry, Q c) ≠ ∞ :=
        ((measure_mono (hBdry_sub.trans Set.inter_subset_right)).trans_lt hFixedBox_lt_top).ne
      have hf5 : paretoMeasure α j (⋃ c ∈ GoodIn, Q c) ≠ ∞ :=
        ((measure_mono (Set.iUnion₂_subset fun c hc => hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne
      have hf12 : paretoMeasure α j (Target \ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) +
          paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \ {v | ∀ i, (v i).2 ≤ (R : ℝ)}) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩
      have hf123 : paretoMeasure α j (Target \ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) +
          paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \ {v | ∀ i, (v i).2 ≤ (R : ℝ)}) +
          paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)}) \ {v | ∀ i, h_step < (v i).1}) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hf12, hf3⟩
      have hf1234 : paretoMeasure α j (Target \ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) +
          paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ)}) \ {v | ∀ i, (v i).2 ≤ (R : ℝ)}) +
          paretoMeasure α j ((Target ∩ {v | ∀ i, (v i).1 ≤ (K : ℝ) ∧ (v i).2 ≤ (R : ℝ)}) \ {v | ∀ i, h_step < (v i).1}) +
          paretoMeasure α j (⋃ c ∈ Bdry, Q c) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hf123, hf4⟩
      have htoReal_le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1234, hf5⟩) hsum_enn
      rw [ENNReal.toReal_add hf1234 hf5, ENNReal.toReal_add hf123 hf4,
        ENNReal.toReal_add hf12 hf3, ENNReal.toReal_add hf1 hf2] at htoReal_le
      have hGoodIn_eq : (paretoMeasure α j (⋃ c ∈ GoodIn, Q c)).toReal =
          ∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal := by
        rw [measure_biUnion_finset (hQ_pairwise_disj.subset (Finset.filter_subset _ _)) (fun c _ => hQ_meas c),
          ENNReal.toReal_sum (fun c hc => ((measure_mono (hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne)]
      have hBdry_eq : (paretoMeasure α j (⋃ c ∈ Bdry, Q c)).toReal =
          ∑ c ∈ Bdry, (paretoMeasure α j (Q c)).toReal := by
        rw [measure_biUnion_finset (hQ_pairwise_disj.subset (Finset.filter_subset _ _)) (fun c _ => hQ_meas c),
          ENNReal.toReal_sum (fun c hc => ((measure_mono (hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne)]
      rw [hGoodIn_eq, hBdry_eq] at htoReal_le
      linarith
    have hGoodIn_par_le_Fixed : ∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal ≤ (paretoMeasure α j FixedBox).toReal := by
      rw [← ENNReal.toReal_sum (fun c hc => ((measure_mono (hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne),
        ← measure_biUnion_finset (hQ_pairwise_disj.subset (Finset.filter_subset _ _)) (fun c _ => hQ_meas c)]
      exact ENNReal.toReal_mono hFixedBox_lt_top.ne
        (measure_mono (Set.iUnion₂_subset fun c hc => hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1))
    -- Use the exact identity (1 - ε) * D ≥ (1 - ε) * (par - γ / 16) = par - γ / 16 - ε * par + ε * (γ / 16)!
    have hD_ge : ∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal - γ / 16 <
        (∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j := by linarith [(abs_lt.mp hGoodIn_x).1]
    have h1mε_pos : 0 ≤ 1 - ε ∨ 1 - ε < 0 := le_or_gt 0 (1 - ε)
    have hε_Fixed : ε * (∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal) < γ / 16 := by
      have : ε * (∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal) ≤ ε * ((paretoMeasure α j FixedBox).toReal + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      exact this.trans_lt hε_mul_Fixed
    rcases h1mε_pos with h1mε_nn | h1mε_neg
    · have hmul : (1 - ε) * (∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal - γ / 16) ≤
          (1 - ε) * ((∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j) :=
        mul_le_mul_of_nonneg_left hD_ge.le h1mε_nn
      have hpos_prod : 0 < ε * (γ / 16) := mul_pos hε_pos (by linarith)
      linarith
    · -- If ε > 1, then FixedBox + 2 < γ / 16, so pareto(Target) - γ < 0 ≤ normalized sum!
      have hpar_le : (paretoMeasure α j Target).toReal ≤ (paretoMeasure α j FixedBox).toReal + 7 * γ / 16 := by
        linarith [hGoodIn_par_ge, hGoodIn_par_le_Fixed]
      have hFixed_lt : (paretoMeasure α j FixedBox).toReal + 2 < γ / 16 := by
        dsimp only [ε] at h1mε_neg
        have hden : 0 < (paretoMeasure α j FixedBox).toReal + 2 := by
          have : 0 ≤ (paretoMeasure α j FixedBox).toReal := ENNReal.toReal_nonneg; linarith
        have hgt1 : 1 < (γ / 16) / ((paretoMeasure α j FixedBox).toReal + 2) := by linarith
        rwa [one_lt_div hden] at hgt1
      have htsum_nn : 0 ≤ (∑' n : OrderedAges j, termProb x n) / H (tail μ (B 0)) x ^ j :=
        div_nonneg (tsum_nonneg fun _ => measureReal_nonneg) (pow_pos hHx j).le
      linarith
  -- **UPPER BOUND**: Split ∑' n : OrderedAges j into age-tail + bounded-age!
  have hupper_bound :
      (∑' n : OrderedAges j, termProb x n) / H (tail μ (B 0)) x ^ j <
        (paretoMeasure α j Target).toReal + γ := by
    let BddAges : Finset (OrderedAges j) :=
      (Fintype.piFinset fun _ : Fin j => Finset.Icc 1 ⌊(K : ℝ) * x⌋₊).attach.filterMap
        (fun p => if hp : StrictAnti p.1 ∧ ∀ i, 1 ≤ p.1 i then some ⟨p.1, hp⟩ else none)
        (fun p₁ p₂ b h1 h2 => by
          by_cases hp₁ : StrictAnti p₁.1 ∧ ∀ i, 1 ≤ p₁.1 i
          · by_cases hp₂ : StrictAnti p₂.1 ∧ ∀ i, 1 ≤ p₂.1 i
            · rw [dif_pos hp₁] at h1; rw [dif_pos hp₂] at h2
              have hval : (⟨p₁.1, hp₁⟩ : OrderedAges j) = ⟨p₂.1, hp₂⟩ := Option.some.inj (h1.trans h2.symm)
              exact Subtype.ext (congrArg (Subtype.val : OrderedAges j → (Fin j → ℕ)) hval)
            · rw [dif_neg hp₂] at h2; cases h2
          · rw [dif_neg hp₁] at h1; cases h1)
    have hmem_BddAges : ∀ n : OrderedAges j, n ∈ BddAges ↔ n.1 ⟨0, hj⟩ ≤ ⌊(K : ℝ) * x⌋₊ := by
      intro n
      rw [Finset.mem_filterMap]
      constructor
      · rintro ⟨⟨m, hm⟩, _, hsome⟩
        by_cases hvalid : StrictAnti m ∧ ∀ i, 1 ≤ m i
        · rw [dif_pos hvalid] at hsome
          have hval : (⟨m, hvalid⟩ : OrderedAges j) = n := Option.some.inj hsome
          have heq : m = n.1 := congrArg Subtype.val hval
          subst heq
          exact (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hm) ⟨0, hj⟩)).2
        · rw [dif_neg hvalid] at hsome; cases hsome
      · intro hle0
        have hm : n.1 ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) := by
          rw [Fintype.mem_piFinset]; intro i
          refine Finset.mem_Icc.mpr ⟨n.2.2 i, ?_⟩
          haveI : NeZero j := ⟨hj.ne'⟩
          exact (n.2.1.antitone (Fin.zero_le i)).trans hle0
        refine ⟨⟨n.1, hm⟩, Finset.mem_attach _ _, ?_⟩
        rw [dif_pos n.2]; rfl
    -- Split tsum = (∑ n ∈ BddAges) + (∑' n ∉ BddAges)
    have hsplit_tsum : ∑' n : OrderedAges j, termProb x n =
        (∑ n ∈ BddAges, termProb x n) + ∑' n : {n : OrderedAges j // n ∉ BddAges}, termProb x n.1 := by
      have hcompl := hterm_summable.sum_add_tsum_compl (s := BddAges)
      have heq_compl : (∑' n : ↑((BddAges : Set (OrderedAges j))ᶜ), termProb x n.1) =
          ∑' n : {n : OrderedAges j // n ∉ BddAges}, termProb x n.1 :=
        (Equiv.subtypeEquivRight (fun _ => by simp only [Set.mem_compl_iff, Finset.mem_coe])).tsum_eq
          (fun n => termProb x n.1)
      rw [← heq_compl, hcompl]
    -- 1. Age tail bound: (∑' n ∉ BddAges) / H(x)^j ≤ C_age * (K + 1/2)^{-(α-1)} < γ / 8
    have htail_piece : (∑' n : {n : OrderedAges j // n ∉ BddAges}, termProb x n.1) / H (tail μ (B 0)) x ^ j < γ / 8 := by
      let g : {n : OrderedAges j // n ∉ BddAges} → {n : Fin j → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1} :=
        fun n => ⟨fun i => n.1.1 i - 1, by
          have hnot : ¬ n.1.1 ⟨0, hj⟩ ≤ ⌊(K : ℝ) * x⌋₊ := fun h => n.2 ((hmem_BddAges n.1).mpr h)
          have h1 : 1 ≤ n.1.1 ⟨0, hj⟩ := n.1.2.2 ⟨0, hj⟩
          show ⌊(K : ℝ) * x⌋₊ < n.1.1 ⟨0, hj⟩ - 1 + 1
          omega⟩
      have hg_inj : Function.Injective g := by
        intro n₁ n₂ heq
        refine Subtype.ext (Subtype.ext (funext fun i => ?_))
        have h1 := n₁.1.2.2 i; have h2 := n₂.1.2.2 i
        have hi := congrFun (congrArg Subtype.val heq) i
        dsimp only [g] at hi; omega
      have hsum_dom : Summable (fun m : {n : Fin j → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1} =>
          ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((m.1 i + 1 : ℕ) : ℝ)))) :=
        hsum_real.subtype _
      have hle_tail : ∑' n : {n : OrderedAges j // n ∉ BddAges}, termProb x n.1 ≤
          ∑' m : {n : Fin j → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
            ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((m.1 i + 1 : ℕ) : ℝ))) := by
        calc
          ∑' n : {n : OrderedAges j // n ∉ BddAges}, termProb x n.1
              ≤ ∑' n : {n : OrderedAges j // n ∉ BddAges},
                  ∏ i : Fin j, tail μ (B 0) (δ' * (x + (((g n).1 i + 1 : ℕ) : ℝ))) := by
                refine (hterm_summable.subtype _).tsum_le_tsum (fun n => ?_) (hsum_dom.comp_injective hg_inj)
                refine (hterm_le_prod n.1).trans_eq (Finset.prod_congr rfl fun i _ => ?_)
                have hi : n.1.1 i - 1 + 1 = n.1.1 i := Nat.sub_add_cancel (n.1.2.2 i)
                simp only [g, hi]
          _ ≤ ∑' m : {n : Fin j → ℕ // ⌊(K : ℝ) * x⌋₊ < n ⟨0, hj⟩ + 1},
                ∏ i : Fin j, tail μ (B 0) (δ' * (x + ((m.1 i + 1 : ℕ) : ℝ))) :=
                tsum_comp_le_tsum_of_inj hsum_dom (fun _ => Finset.prod_nonneg fun _ _ => tail_nonneg _ _ _) hg_inj
      exact ((div_le_div_of_nonneg_right hle_tail (pow_pos hHx j).le).trans hage_x).trans_lt hK_age
    -- 2. Bounded-age terms: split each n ∈ BddAges into (small-age strip) + (size tail) + (GoodIn) + (GoodOutFluid) + (Bdry)
    -- If n ∈ BddAges has some i₀ with n.1 i₀ ≤ ⌊h_step * x⌋₊: bound termProb x n by tail(δ' x) * ∏_{i ≠ i₀} tail(δ'(x + n i))!
    -- Otherwise (all n.1 i > ⌊h_step * x⌋₊, hence (n.1 i : ℝ) / x > h_step): split U n into
    --   {∃ i, R * x < b i} ∪ ⋃ c ∈ GoodIn ∪ GoodOutFluid ∪ Bdry with n.1 ∈ ageBox c, sizeBox c!
    let BddStrip := BddAges.filter fun n => ∃ i₀ : Fin j, n.1 i₀ ≤ ⌊h_step * x⌋₊
    let BddMain := BddAges.filter fun n => ∀ i : Fin j, ⌊h_step * x⌋₊ < n.1 i
    have hBdd_split : ∑ n ∈ BddAges, termProb x n =
        (∑ n ∈ BddStrip, termProb x n) + ∑ n ∈ BddMain, termProb x n := by
      have hcompl : BddMain = BddAges.filter (fun n => ¬ ∃ i₀ : Fin j, n.1 i₀ ≤ ⌊h_step * x⌋₊) := by
        ext n; simp [BddMain, not_exists, not_le]
      rw [hcompl, Finset.sum_filter_add_sum_filter_not]
    -- 2a. Small-age strip piece < γ / 8
    have hstrip_piece : (∑ n ∈ BddStrip, termProb x n) / H (tail μ (B 0)) x ^ j < γ / 8 := by
      have hle_strip : ∑ n ∈ BddStrip, termProb x n ≤
          ∑ i₀ : Fin j,
            ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
                if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
              (tail μ (B 0) (δ' * x)) *
                ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))) := by
        have heach_n : ∀ n ∈ BddStrip,
            termProb x n ≤ ∑ i₀ : Fin j,
              if n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                  if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) then
                (tail μ (B 0) (δ' * x)) *
                  ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))
              else 0 := by
          intro n hn
          rcases (Finset.mem_filter.mp hn).2 with ⟨i₀, hi₀⟩
          have hleK : n.1 ⟨0, hj⟩ ≤ ⌊(K : ℝ) * x⌋₊ := (hmem_BddAges n).mp (Finset.mem_filter.mp hn).1
          have hmem_pi : n.1 ∈ Fintype.piFinset (fun i : Fin j =>
              if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) := by
            rw [Fintype.mem_piFinset]; intro i
            split_ifs with heq
            · subst heq; exact Finset.mem_Icc.mpr ⟨n.2.2 i, hi₀⟩
            · haveI : NeZero j := ⟨hj.ne'⟩
              exact Finset.mem_Icc.mpr ⟨n.2.2 i, (n.2.1.antitone (Fin.zero_le i)).trans hleK⟩
          have hterm_le_i₀ : termProb x n ≤
              (tail μ (B 0) (δ' * x)) *
                ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ))) := by
            refine (hterm_le_prod n).trans ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => tail_nonneg _ _ _)
            exact tail_antitone μ (B 0) (by linarith [mul_nonneg hδ'.le (Nat.cast_nonneg (α := ℝ) (n.1 i₀))])
          calc
            termProb x n ≤ if n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) then
                  (tail μ (B 0) (δ' * x)) *
                    ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))
                else 0 := by rw [if_pos hmem_pi]; exact hterm_le_i₀
            _ ≤ _ := Finset.single_le_sum (f := fun i₀ : Fin j =>
                if n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                    if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) then
                  (tail μ (B 0) (δ' * x)) *
                    ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))
                else 0) (fun _ _ => by
                  split_ifs
                  · exact mul_nonneg (tail_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => tail_nonneg _ _ _)
                  · exact le_rfl) (Finset.mem_univ i₀)
        calc
          ∑ n ∈ BddStrip, termProb x n
              ≤ ∑ n ∈ BddStrip, ∑ i₀ : Fin j,
                  if n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                      if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) then
                    (tail μ (B 0) (δ' * x)) *
                      ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))
                  else 0 := Finset.sum_le_sum heach_n
          _ = ∑ i₀ : Fin j, ∑ n ∈ BddStrip.filter (fun n => n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                  if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊)),
                (tail μ (B 0) (δ' * x)) *
                  ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i₀ _ => (Finset.sum_filter _ _).symm
          _ ≤ ∑ i₀ : Fin j, ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
                  if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
                (tail μ (B 0) (δ' * x)) *
                  ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))) := by
                refine Finset.sum_le_sum fun i₀ _ => ?_
                have hsub_map : (BddStrip.filter (fun n => n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                    if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊))).map
                    ⟨Subtype.val, Subtype.val_injective⟩ ⊆
                    Fintype.piFinset (fun i : Fin j =>
                      if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) := by
                  intro m hm
                  rcases Finset.mem_map.mp hm with ⟨n, hn, rfl⟩
                  exact (Finset.mem_filter.mp hn).2
                calc
                  ∑ n ∈ BddStrip.filter (fun n => n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                      if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊)),
                      (tail μ (B 0) (δ' * x)) *
                        ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))
                      = ∑ m ∈ (BddStrip.filter (fun n => n.1 ∈ Fintype.piFinset (fun i : Fin j =>
                          if i = i₀ then Finset.Icc 1 ⌊h_step * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊))).map
                          ⟨Subtype.val, Subtype.val_injective⟩,
                        (tail μ (B 0) (δ' * x)) *
                          ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))) :=
                        (Finset.sum_map _ ⟨Subtype.val, Subtype.val_injective⟩
                          (fun m : Fin j → ℕ => (tail μ (B 0) (δ' * x)) *
                            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))))).symm
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_map fun _ _ _ =>
                        mul_nonneg (tail_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => tail_nonneg _ _ _)
      exact ((div_le_div_of_nonneg_right hle_strip (pow_pos hHx j).le).trans hstrip_x).trans_lt hd_strip
    -- 2b. Main bounded-age terms BddMain: split U n into size-tail + GoodIn + GoodOutFluid + Bdry!
    have hmain_bound : ∀ n ∈ BddMain,
        termProb x n ≤
          (∑ i₀ : Fin j, (tail μ (B 0) ((R : ℝ) * x)) *
            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) +
          (∑ c ∈ GoodIn.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) +
          ε * (∑ c ∈ GoodOutFluid.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) +
          (∑ c ∈ Bdry.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) := by
      intro n hn
      have hn_bdd : n.1 ⟨0, hj⟩ ≤ ⌊(K : ℝ) * x⌋₊ := (hmem_BddAges n).mp (Finset.mem_filter.mp hn).1
      have hn_gt_h : ∀ i, h_step < (n.1 i : ℝ) / x := fun i => by
        rw [lt_div_iff₀ hx]
        exact (Nat.floor_lt (by positivity)).mp ((Finset.mem_filter.mp hn).2 i)
      have hn_le_K : ∀ i, (n.1 i : ℝ) / x ≤ (K : ℝ) := fun i => by
        rw [div_le_iff₀ hx]
        haveI : NeZero j := ⟨hj.ne'⟩
        have hle : n.1 i ≤ ⌊(K : ℝ) * x⌋₊ := (n.2.1.antitone (Fin.zero_le i)).trans hn_bdd
        exact (Nat.le_floor_iff (by positivity)).mp hle
      -- Every b ∈ U n lies in {∃ i, R * x < b i} ∪ ⋃ c ∈ (GoodIn ∪ GoodOutFluid ∪ Bdry) with n.1 ∈ ageBox c, sizeBox c!
      let C_in := GoodIn.filter (fun c => n.1 ∈ ageBox c)
      let C_out := GoodOutFluid.filter (fun c => n.1 ∈ ageBox c)
      let C_bd := Bdry.filter (fun c => n.1 ∈ ageBox c)
      let BigSize (i₀ : Fin j) : Set (Fin j → ℝ) :=
        Set.univ.pi fun i => if i = i₀ then Set.Ioi ((R : ℝ) * x) else Set.Ioi (δ' * (x + (n.1 i : ℝ)))
      have hBig_meas : ∀ i₀, MeasurableSet (BigSize i₀) := fun i₀ =>
        MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Ioi
      have hBig_prob : ∀ i₀, P_pi.real (BigSize i₀) =
          (tail μ (B 0) ((R : ℝ) * x)) *
            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ))) := fun i₀ => by
        rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp only [↓reduceIte, Measure.map_apply (h.measurableB 0) measurableSet_Ioi]; rfl
        · refine Finset.prod_congr rfl fun i hi => ?_
          simp only [if_neg (Finset.ne_of_mem_erase hi), Measure.map_apply (h.measurableB 0) measurableSet_Ioi]; rfl
      -- Pointwise integrand bound on U n:
      let g_up : (Fin j → ℝ) → ℝ := fun b =>
        (∑ i₀ : Fin j, (BigSize i₀).indicator (fun _ => (1 : ℝ)) b) +
        (∑ c ∈ C_in, (sizeBox c).indicator (fun _ => (1 : ℝ)) b) +
        (∑ c ∈ C_out, (sizeBox c).indicator (fun _ => ε) b) +
        (∑ c ∈ C_bd, (sizeBox c).indicator (fun _ => (1 : ℝ)) b)
      have hg_up_int : Integrable g_up P_pi := by
        refine (((integrable_finsetSum _ fun i₀ _ => (integrable_const (1 : ℝ)).indicator (hBig_meas i₀)).add
          (integrable_finsetSum _ fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c))).add
          (integrable_finsetSum _ fun c _ => (integrable_const ε).indicator (hsizeBox_meas c))).add
          (integrable_finsetSum _ fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c))
      have hpw : ∀ b : Fin j → ℝ,
          (U n).indicator (fun b => μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0}) b ≤
            g_up b := by
        intro b
        have hg_nn_parts :
            0 ≤ ∑ i₀ : Fin j, (BigSize i₀).indicator (fun _ => (1 : ℝ)) b ∧
            0 ≤ ∑ c ∈ C_in, (sizeBox c).indicator (fun _ => (1 : ℝ)) b ∧
            0 ≤ ∑ c ∈ C_out, (sizeBox c).indicator (fun _ => ε) b ∧
            0 ≤ ∑ c ∈ C_bd, (sizeBox c).indicator (fun _ => (1 : ℝ)) b :=
          ⟨Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
           Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
           Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hε_pos.le) _,
           Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _⟩
        by_cases hbU : b ∈ U n
        · rw [Set.indicator_of_mem hbU]
          by_cases hbR : ∀ i, b i ≤ (R : ℝ) * x
          · -- Covered by some c ∈ Grid!
            have hv_thr : ∀ i, δ' * (1 + (n.1 i : ℝ) / x) < b i / x := fun i => by
              rw [lt_div_iff₀ hx]
              have hrew : δ' * (1 + (n.1 i : ℝ) / x) * x = δ' * (x + (n.1 i : ℝ)) := by field_simp [hx.ne']
              rw [hrew]; exact hbU.2 i
            have hv_R : ∀ i, b i / x ≤ (R : ℝ) := fun i => (div_le_iff₀ hx).mpr (hbR i)
            rcases hGrid_covers (fun i => ((n.1 i : ℝ) / x, b i / x))
              (fun i => ⟨hn_gt_h i, hn_le_K i, hv_thr i, hv_R i⟩) with ⟨c, hcG, hvQ⟩
            have hn_in : n.1 ∈ ageBox c := (hmem_ageBox_iff c n.1).mpr fun i => (hvQ i trivial).1
            have hb_in : b ∈ sizeBox c := (hmem_sizeBox_iff c b).mpr fun i => (hvQ i trivial).2
            by_cases hdisj : Disjoint (K_cl c) F_bdry
            · rcases cube_trichotomy_of_disjoint_boundary hs1 hρ (hKcl_conn c) hdisj with hIn | hOut | hDisj
              · have hc_mem : c ∈ C_in := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcG, hIn⟩, hn_in⟩
                have h1 : (1 : ℝ) ≤ ∑ c' ∈ C_in, (sizeBox c').indicator (fun _ => (1 : ℝ)) b := by
                  calc (1 : ℝ) = (sizeBox c).indicator (fun _ => (1 : ℝ)) b := (Set.indicator_of_mem hb_in (fun _ => (1 : ℝ))).symm
                    _ ≤ _ := Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hc_mem
                exact (hPx_le1 n b).trans (by dsimp only [g_up]; linarith)
              · have hc_mem : c ∈ C_out := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcG, hOut⟩, hn_in⟩
                have hpx : μ.real {ω | x < (runWithPins s hj n.1 b (restData s hj n.1 A B ω)).headD 0} ≤ ε :=
                  hout_x n.1 b (Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcG, hOut⟩, hQ_sub_Kcl c hvQ⟩)
                have h1 : ε ≤ ∑ c' ∈ C_out, (sizeBox c').indicator (fun _ => ε) b := by
                  calc ε = (sizeBox c).indicator (fun _ => ε) b := (Set.indicator_of_mem hb_in (fun _ => ε)).symm
                    _ ≤ _ := Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => hε_pos.le) _) hc_mem
                exact hpx.trans (by dsimp only [g_up]; linarith)
              · -- Impossible: v ∈ Q c ⊆ K_cl c and v ∈ {admissibleMarks ∧ z > δ'(1+a)} ∩ G!
                have hv_adm : admissibleMarks (fun i => ((n.1 i : ℝ) / x, b i / x)) := by
                  refine ⟨fun i₁ i₂ hlt => (div_lt_div_iff_of_pos_right hx).mpr (by exact_mod_cast n.2.1 hlt),
                    fun i => ⟨hh_pos.trans (hn_gt_h i), (mul_pos hδ' (by linarith [hh_pos.trans (hn_gt_h i)])).trans (hv_thr i)⟩⟩
                exact absurd ⟨⟨hv_adm, hv_thr⟩, hbU.1⟩ (Set.disjoint_left.mp hDisj (hQ_sub_Kcl c hvQ))
            · have hc_mem : c ∈ C_bd := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcG, hdisj⟩, hn_in⟩
              have h1 : (1 : ℝ) ≤ ∑ c' ∈ C_bd, (sizeBox c').indicator (fun _ => (1 : ℝ)) b := by
                calc (1 : ℝ) = (sizeBox c).indicator (fun _ => (1 : ℝ)) b := (Set.indicator_of_mem hb_in (fun _ => (1 : ℝ))).symm
                  _ ≤ _ := Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hc_mem
              exact (hPx_le1 n b).trans (by dsimp only [g_up]; linarith)
          · push Not at hbR
            rcases hbR with ⟨i₀, hi₀⟩
            have hbBig : b ∈ BigSize i₀ := by
              intro i _
              dsimp only [BigSize]; split_ifs with heq
              · subst heq; exact hi₀
              · exact hbU.2 i
            have h1 : (1 : ℝ) ≤ ∑ i₁ : Fin j, (BigSize i₁).indicator (fun _ => (1 : ℝ)) b := by
              calc (1 : ℝ) = (BigSize i₀).indicator (fun _ => (1 : ℝ)) b := (Set.indicator_of_mem hbBig (fun _ => (1 : ℝ))).symm
                _ ≤ _ := Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i₀)
            exact (hPx_le1 n b).trans (by dsimp only [g_up]; linarith)
        · rw [Set.indicator_of_notMem hbU]; dsimp only [g_up]; linarith
      rw [hterm_eq_int n]
      have hle_int := integral_mono_of_nonneg (ae_of_all _ fun b => Set.indicator_nonneg (fun _ _ => hPx_nn n b) _)
        hg_up_int (ae_of_all _ hpw)
      refine hle_int.trans_eq ?_
      dsimp only [g_up]
      rw [integral_add, integral_add, integral_add,
        integral_finsetSum _ (fun i₀ _ => (integrable_const (1 : ℝ)).indicator (hBig_meas i₀)),
        integral_finsetSum _ (fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c)),
        integral_finsetSum _ (fun c _ => (integrable_const ε).indicator (hsizeBox_meas c)),
        integral_finsetSum _ (fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c))]
      · simp_rw [MeasureTheory.integral_indicator_const _ (hBig_meas _),
          MeasureTheory.integral_indicator_const _ (hsizeBox_meas _), smul_eq_mul, mul_one, hBig_prob]
        rw [← Finset.sum_mul, mul_comm _ ε]
      · exact integrable_finsetSum _ fun i₀ _ => (integrable_const (1 : ℝ)).indicator (hBig_meas i₀)
      · exact integrable_finsetSum _ fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c)
      · exact (integrable_finsetSum _ fun i₀ _ => (integrable_const (1 : ℝ)).indicator (hBig_meas i₀)).add
          (integrable_finsetSum _ fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c))
      · exact integrable_finsetSum _ fun c _ => (integrable_const ε).indicator (hsizeBox_meas c)
      · exact ((integrable_finsetSum _ fun i₀ _ => (integrable_const (1 : ℝ)).indicator (hBig_meas i₀)).add
          (integrable_finsetSum _ fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c))).add
          (integrable_finsetSum _ fun c _ => (integrable_const ε).indicator (hsizeBox_meas c))
      · exact integrable_finsetSum _ fun c _ => (integrable_const (1 : ℝ)).indicator (hsizeBox_meas c)
    -- Sum hmain_bound over n ∈ BddMain and bound each of the 4 sums!
    have hsum_sub_disc : ∀ F_sub : Finset (Fin j → ℕ × ℕ),
        ∑ n ∈ BddMain, ∑ c ∈ F_sub.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c) ≤
          ∑ c ∈ F_sub, discBox c x := by
      intro F_sub
      simp_rw [hdiscBox_eq]
      have h1 : ∀ n ∈ BddMain,
          ∑ c ∈ F_sub.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c) =
          ∑ c ∈ F_sub, if n.1 ∈ ageBox c then P_pi.real (sizeBox c) else 0 := fun _ _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← Finset.sum_filter]
      have hsub_map : (BddMain.filter fun n => n.1 ∈ ageBox c).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ ageBox c := by
        intro m hm
        rcases Finset.mem_map.mp hm with ⟨n, hn, rfl⟩
        exact (Finset.mem_filter.mp hn).2
      calc
        ∑ n ∈ BddMain.filter (fun n => n.1 ∈ ageBox c), P_pi.real (sizeBox c)
            = ∑ _m ∈ (BddMain.filter fun n => n.1 ∈ ageBox c).map ⟨Subtype.val, Subtype.val_injective⟩,
                P_pi.real (sizeBox c) :=
              (Finset.sum_map _ ⟨Subtype.val, Subtype.val_injective⟩ (fun _ : Fin j → ℕ => P_pi.real (sizeBox c))).symm
        _ ≤ ∑ _m ∈ ageBox c, P_pi.real (sizeBox c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_map fun _ _ _ => measureReal_nonneg
    have hsum_size_le :
        (∑ n ∈ BddMain, ∑ i₀ : Fin j, (tail μ (B 0) ((R : ℝ) * x)) *
          ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) ≤
        ∑ i₀ : Fin j,
          ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
              if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
            (tail μ (B 0) ((R : ℝ) * x)) *
              ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i₀ _ => ?_
      have hsub_map : BddMain.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Fintype.piFinset (fun i : Fin j =>
            if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊) := by
        intro m hm
        rcases Finset.mem_map.mp hm with ⟨n, hn, rfl⟩
        have hle0 := (hmem_BddAges n).mp (Finset.mem_filter.mp hn).1
        rw [Fintype.mem_piFinset]; intro i
        haveI : NeZero j := ⟨hj.ne'⟩
        split_ifs <;> exact Finset.mem_Icc.mpr ⟨n.2.2 i, (n.2.1.antitone (Fin.zero_le i)).trans hle0⟩
      calc
        ∑ n ∈ BddMain, (tail μ (B 0) ((R : ℝ) * x)) *
            ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))
            = ∑ m ∈ BddMain.map ⟨Subtype.val, Subtype.val_injective⟩, (tail μ (B 0) ((R : ℝ) * x)) *
                ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))) :=
              (Finset.sum_map _ ⟨Subtype.val, Subtype.val_injective⟩
                (fun m : Fin j → ℕ => (tail μ (B 0) ((R : ℝ) * x)) *
                  ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ))))).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_map fun _ _ _ =>
              mul_nonneg (tail_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => tail_nonneg _ _ _)
    have hGoodIn_par_le_Target : ∑ c ∈ GoodIn, (paretoMeasure α j (Q c)).toReal ≤ (paretoMeasure α j Target).toReal := by
      rw [← ENNReal.toReal_sum (fun c hc => ((measure_mono (hQ_sub_FixedBox c (Finset.mem_filter.mp hc).1)).trans_lt hFixedBox_lt_top).ne),
        ← measure_biUnion_finset (hQ_pairwise_disj.subset (Finset.filter_subset _ _)) (fun c _ => hQ_meas c)]
      refine ENNReal.toReal_mono hTarget_lt_top.ne (measure_mono (Set.iUnion₂_subset fun c hc v hv => ?_))
      have h1 := (Finset.mem_filter.mp hc).2 (hQ_sub_Kcl c hv)
      exact ⟨h1.1, interior_subset h1.2⟩
    have hmain_sum : ∑ n ∈ BddMain, termProb x n ≤
        (∑ i₀ : Fin j,
          ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
              if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
            (tail μ (B 0) ((R : ℝ) * x)) *
              ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ)))) +
        (∑ c ∈ GoodIn, discBox c x) +
        ε * (∑ c ∈ GoodOutFluid, discBox c x) +
        (∑ c ∈ Bdry, discBox c x) := by
      calc
        ∑ n ∈ BddMain, termProb x n
            ≤ ∑ n ∈ BddMain, ((∑ i₀ : Fin j, (tail μ (B 0) ((R : ℝ) * x)) *
                ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) +
              (∑ c ∈ GoodIn.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) +
              ε * (∑ c ∈ GoodOutFluid.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) +
              (∑ c ∈ Bdry.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c))) :=
                Finset.sum_le_sum hmain_bound
        _ = (∑ n ∈ BddMain, ∑ i₀ : Fin j, (tail μ (B 0) ((R : ℝ) * x)) *
              ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) +
            (∑ n ∈ BddMain, ∑ c ∈ GoodIn.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) +
            ε * (∑ n ∈ BddMain, ∑ c ∈ GoodOutFluid.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) +
            (∑ n ∈ BddMain, ∑ c ∈ Bdry.filter (fun c => n.1 ∈ ageBox c), P_pi.real (sizeBox c)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
              have h1 := hsum_size_le
              have h2 := hsum_sub_disc GoodIn
              have h3 := mul_le_mul_of_nonneg_left (hsum_sub_disc GoodOutFluid) hε_pos.le
              have h4 := hsum_sub_disc Bdry
              linarith
    have hmain_div : (∑ n ∈ BddMain, termProb x n) / H (tail μ (B 0)) x ^ j ≤
        (∑ i₀ : Fin j,
          ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
              if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
            (tail μ (B 0) ((R : ℝ) * x)) *
              ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ)))) / H (tail μ (B 0)) x ^ j +
        (∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j +
        ε * ((∑ c ∈ GoodOutFluid, discBox c x) / H (tail μ (B 0)) x ^ j) +
        (∑ c ∈ Bdry, discBox c x) / H (tail μ (B 0)) x ^ j := by
      have hrew : (∑ i₀ : Fin j,
          ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
              if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
            (tail μ (B 0) ((R : ℝ) * x)) *
              ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ)))) / H (tail μ (B 0)) x ^ j +
        (∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j +
        ε * ((∑ c ∈ GoodOutFluid, discBox c x) / H (tail μ (B 0)) x ^ j) +
        (∑ c ∈ Bdry, discBox c x) / H (tail μ (B 0)) x ^ j =
        ((∑ i₀ : Fin j,
          ∑ m ∈ Fintype.piFinset (fun i : Fin j =>
              if i = i₀ then Finset.Icc 1 ⌊(K : ℝ) * x⌋₊ else Finset.Icc 1 ⌊(K : ℝ) * x⌋₊),
            (tail μ (B 0) ((R : ℝ) * x)) *
              ∏ i ∈ Finset.univ.erase i₀, tail μ (B 0) (δ' * (x + (m i : ℝ)))) +
        (∑ c ∈ GoodIn, discBox c x) +
        ε * (∑ c ∈ GoodOutFluid, discBox c x) +
        (∑ c ∈ Bdry, discBox c x)) / H (tail μ (B 0)) x ^ j := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hmain_sum (pow_pos hHx j).le
    have hGoodIn_up : (∑ c ∈ GoodIn, discBox c x) / H (tail μ (B 0)) x ^ j <
        (paretoMeasure α j Target).toReal + γ / 16 := by
      linarith [(abs_lt.mp hGoodIn_x).2, hGoodIn_par_le_Target]
    have hOut_up : ε * ((∑ c ∈ GoodOutFluid, discBox c x) / H (tail μ (B 0)) x ^ j) < γ / 16 :=
      (mul_lt_mul_of_pos_left hGoodOut_x hε_pos).trans hε_mul_Fixed
    have htot_split : (∑' n : OrderedAges j, termProb x n) / H (tail μ (B 0)) x ^ j =
        (∑ n ∈ BddStrip, termProb x n) / H (tail μ (B 0)) x ^ j +
        (∑ n ∈ BddMain, termProb x n) / H (tail μ (B 0)) x ^ j +
        (∑' n : {n : OrderedAges j // n ∉ BddAges}, termProb x n.1) / H (tail μ (B 0)) x ^ j := by
      rw [hsplit_tsum, hBdd_split]; ring
    linarith [htot_split, hstrip_piece, htail_piece, hmain_div, hsize_x, hR_size, hGoodIn_up, hOut_up, hBdry_x]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end MasterPrescribedMarksLimit

end

end FossHalfLoad

#print axioms FossHalfLoad.paretoMeasure_box_eq
#print axioms FossHalfLoad.discrete_box_tendsto_paretoMeasure
#print axioms FossHalfLoad.prescribed_marks_sum_limit



