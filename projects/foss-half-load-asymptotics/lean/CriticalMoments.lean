import Critical
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

section GaussianIncrements

/-- For `α ≥ 2`, every rational increment `f b - f a` (`0 ≤ a ≤ b`) of a `CriticalLaw α ν`
    has law `gaussianReal 0 (b - a)`. -/
theorem criticalLaw_gaussian_increment {α : ℝ} {ν : Measure Path}
    (hα : 2 ≤ α) (hC : CriticalLaw α ν)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ν.map (fun f : Path => f b - f a) =
      gaussianReal 0 ⟨((b - a : ℚ) : ℝ), by exact_mod_cast sub_nonneg.mpr hab⟩ := by
  haveI : IsProbabilityMeasure ν := hC.1
  let v : ℝ≥0 := ⟨((b - a : ℚ) : ℝ), by exact_mod_cast sub_nonneg.mpr hab⟩
  let g : Path → ℝ := fun f => f b - f a
  have hg_meas : Measurable g := (measurable_pi_apply b).sub (measurable_pi_apply a)
  haveI : IsProbabilityMeasure (ν.map g) := Measure.isProbabilityMeasure_map hg_meas.aemeasurable
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_apply_real, charFun_gaussianReal]
  have hcont : Continuous (fun x : ℝ => Complex.exp ((u * x : ℝ) * Complex.I)) := by
    fun_prop
  have hmap : ∫ x : ℝ, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂(ν.map g) =
      ∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂ν := by
    have h1 := integral_map (μ := ν) hg_meas.aemeasurable
      (f := fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) (by fun_prop)
    simpa [g, Complex.ofReal_mul] using h1
  rw [hmap, hC.2.2.1 a b ha hab u]
  unfold characteristicExponent
  rw [if_neg (not_lt.mpr hα)]
  congr 1
  simp only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  change (((b - a : ℚ) : ℝ) : ℂ) * (-((u : ℂ) ^ (2 : ℕ)) / 2) =
    (u : ℂ) * 0 * Complex.I - (((b - a : ℚ) : ℝ) : ℂ) * (u : ℂ) ^ (2 : ℕ) / 2
  ring

/-- For `α ≥ 2`, `f 1` under `CriticalLaw α ν` has standard normal law `gaussianReal 0 1`. -/
theorem criticalLaw_eval_one_gaussian {α : ℝ} {ν : Measure Path}
    (hα : 2 ≤ α) (hC : CriticalLaw α ν) :
    ν.map (fun f : Path => f 1) = gaussianReal 0 1 := by
  haveI : IsProbabilityMeasure ν := hC.1
  have hinc := criticalLaw_gaussian_increment hα hC (a := 0) (b := 1) le_rfl (by norm_num)
  have hae : (fun f : Path => f 1) =ᵐ[ν] (fun f : Path => f 1 - f 0) :=
    hC.2.1.mono fun f hf => by simp [hf.1]
  rw [Measure.map_congr hae, hinc]
  congr 1
  apply Subtype.ext
  simp

/-- Symmetry of `gaussianReal 0 v`: for `v ≠ 0`, `gaussianReal 0 v (Ioi 0) = 2⁻¹`. -/
lemma gaussianReal_Ioi_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Ioi (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  have hsym : gaussianReal 0 v (Set.Iio (0 : ℝ)) = gaussianReal 0 v (Set.Ioi (0 : ℝ)) := by
    have hneg := gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    rw [neg_zero] at hneg
    have h1 := Measure.map_apply (μ := gaussianReal 0 v) (s := Set.Ioi (0 : ℝ))
      measurable_neg measurableSet_Ioi
    rw [hneg] at h1
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    rw [hpre] at h1
    exact h1.symm
  have hzero : gaussianReal 0 v ({0} : Set ℝ) = 0 := by
    haveI := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
    exact measure_singleton 0
  have huniv : Set.univ = Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) ∪ Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      true_iff]
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := by
    rw [Set.disjoint_left]; intro x hx h0; simp only [Set.mem_Iio, Set.mem_singleton_iff] at hx h0; linarith
  have hdisj2 : Disjoint (Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ)) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]; rintro x (hx | h0) hx'
    · simp only [Set.mem_Iio, Set.mem_Ioi] at hx hx'; linarith
    · simp only [Set.mem_singleton_iff, Set.mem_Ioi] at h0 hx'; linarith
  have hsum : (1 : ℝ≥0∞) = gaussianReal 0 v (Set.Ioi 0) + gaussianReal 0 v (Set.Ioi 0) := by
    calc
      (1 : ℝ≥0∞) = gaussianReal 0 v Set.univ := (measure_univ).symm
      _ = gaussianReal 0 v (Set.Iio 0 ∪ {0} ∪ Set.Ioi 0) := by rw [huniv]
      _ = gaussianReal 0 v (Set.Iio 0 ∪ {0}) + gaussianReal 0 v (Set.Ioi 0) :=
            measure_union hdisj2 measurableSet_Ioi
      _ = gaussianReal 0 v (Set.Iio 0) + gaussianReal 0 v {0} + gaussianReal 0 v (Set.Ioi 0) := by
            rw [measure_union hdisj1 (measurableSet_singleton 0)]
      _ = gaussianReal 0 v (Set.Ioi 0) + gaussianReal 0 v (Set.Ioi 0) := by
            rw [hsym, hzero, add_zero]
  rw [← two_mul] at hsum
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  calc
    gaussianReal 0 v (Set.Ioi 0)
        = (2 : ℝ≥0∞)⁻¹ * (2 * gaussianReal 0 v (Set.Ioi 0)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [← hsum]
    _ = (2 : ℝ≥0∞)⁻¹ := mul_one _

end GaussianIncrements

section DyadicSupremum

/-- Dyadic grid point `j / 2^n` in `ℚ`. -/
def dyadicGrid (n j : ℕ) : ℚ := (j : ℚ) / ((2 ^ n : ℕ) : ℚ)

/-- Maximum of a path `f : ℚ → ℝ` over the `n`-th dyadic grid in `[0, 1]`. -/
def dyadicMax (n : ℕ) (f : Path) : ℝ :=
  (Finset.range (2 ^ n + 1)).sup' ⟨0, by simp⟩ (fun j => f (dyadicGrid n j))

lemma dyadicGrid_mem_Icc {n j : ℕ} (hj : j ≤ 2 ^ n) :
    dyadicGrid n j ∈ Set.Icc (0 : ℚ) 1 := by
  have h2 : (0 : ℚ) < ((2 ^ n : ℕ) : ℚ) := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg j) h2.le, (div_le_one h2).mpr (by exact_mod_cast hj)⟩

lemma dyadicGrid_succ_double (n j : ℕ) :
    dyadicGrid (n + 1) (2 * j) = dyadicGrid n j := by
  unfold dyadicGrid
  push_cast
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [h2]
  ring

lemma dyadicMax_mono_step (n : ℕ) (f : Path) : dyadicMax n f ≤ dyadicMax (n + 1) f := by
  unfold dyadicMax
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj' : j ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2j : 2 * j ∈ Finset.range (2 ^ (n + 1) + 1) := by
    rw [Finset.mem_range, pow_succ]; omega
  rw [← dyadicGrid_succ_double n j]
  exact Finset.le_sup' (f := fun k => f (dyadicGrid (n + 1) k)) h2j

lemma dyadicMax_mono (f : Path) : Monotone (fun n => dyadicMax n f) :=
  monotone_nat_of_le_succ fun n => dyadicMax_mono_step n f

lemma dyadicMax_measurable (n : ℕ) : Measurable (dyadicMax n) := by
  unfold dyadicMax
  suffices ∀ m : ℕ, Measurable (fun f : Path =>
      (Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun j => f (dyadicGrid n j))) from this (2 ^ n)
  intro m
  induction m with
  | zero =>
    have heq : (fun f : Path => (Finset.range 1).sup' ⟨0, by simp⟩ (fun j => f (dyadicGrid n j))) =
        fun f => f (dyadicGrid n 0) := by ext f; simp
    rw [heq]; exact measurable_pi_apply _
  | succ m ih =>
    have heq : (fun f : Path => (Finset.range (m + 2)).sup' ⟨0, by simp⟩ (fun j => f (dyadicGrid n j))) =
        fun f => max (f (dyadicGrid n (m + 1)))
          ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun j => f (dyadicGrid n j))) := by
      ext f
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hj' : j < m + 2 := Finset.mem_range.mp hj
        by_cases hjm : j = m + 1
        · subst hjm; exact le_max_left _ _
        · exact le_trans (Finset.le_sup' (f := fun k => f (dyadicGrid n k))
            (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
      · refine max_le ?_ ?_
        · exact Finset.le_sup' (f := fun k => f (dyadicGrid n k)) (Finset.mem_range.mpr (by omega))
        · refine Finset.sup'_le _ _ fun j hj =>
            Finset.le_sup' (f := fun k => f (dyadicGrid n k))
              (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    rw [heq]
    exact (measurable_pi_apply _).max ih

lemma dyadicMax_le_supOnUnit {f : Path} (hbdd : BddAbove (f '' Set.Icc (0 : ℚ) 1)) (n : ℕ) :
    dyadicMax n f ≤ supOnUnit f := by
  unfold dyadicMax supOnUnit
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj' : j ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact le_csSup hbdd ⟨dyadicGrid n j, dyadicGrid_mem_Icc hj', rfl⟩

/-- For `α ≥ 2`, `supOnUnit f = ⨆ n, dyadicMax n f` almost surely under any `CriticalLaw α ν`. -/
theorem supOnUnit_eq_iSup_dyadic_ae_gaussian {α : ℝ} {ν : Measure Path}
    (hα : 2 ≤ α) (hC : CriticalLaw α ν) :
    ∀ᵐ f ∂ν, supOnUnit f = ⨆ n : ℕ, dyadicMax n f := by
  haveI : IsProbabilityMeasure ν := hC.1
  -- For each fixed q ∈ [0, 1] ∩ ℚ, approximate q from below by dyadic d_n = ⌊q * 2^n⌋ / 2^n
  have hper_q : ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
      ∀ᵐ f ∂ν, f q ≤ ⨆ n : ℕ, dyadicMax n f := by
    intro q hq0 hq1
    let jn : ℕ → ℕ := fun n => Nat.floor ((q : ℝ) * ((2 ^ n : ℕ) : ℝ))
    let dn : ℕ → ℚ := fun n => dyadicGrid n (jn n)
    have hjn_le : ∀ n, jn n ≤ 2 ^ n := fun n => by
      dsimp only [jn]
      have h1 : (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ n)]
      exact Nat.floor_le_of_le h1
    have hdn_le_q : ∀ n, dn n ≤ q := fun n => by
      dsimp only [dn, dyadicGrid, jn]
      have h2 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      have hfl : ((Nat.floor ((q : ℝ) * ((2 ^ n : ℕ) : ℝ)) : ℕ) : ℝ) ≤ (q : ℝ) * ((2 ^ n : ℕ) : ℝ) :=
        Nat.floor_le (mul_nonneg (by exact_mod_cast hq0) h2.le)
      have hdiv : ((Nat.floor ((q : ℝ) * ((2 ^ n : ℕ) : ℝ)) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (q : ℝ) :=
        (div_le_iff₀ h2).mpr hfl
      have hdiv' : ((dn n : ℚ) : ℝ) ≤ (q : ℝ) := by
        dsimp only [dn, dyadicGrid]
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
        exact hdiv
      exact Rat.cast_le.mp hdiv'
    have hdn_nn : ∀ n, 0 ≤ dn n := fun n => (dyadicGrid_mem_Icc (hjn_le n)).1
    have hq_sub_dn : ∀ n, ((q - dn n : ℚ) : ℝ) ≤ (1 / 2 : ℝ) ^ n := fun n => by
      have h2 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      have hlt : (q : ℝ) * ((2 ^ n : ℕ) : ℝ) < ((jn n : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdn_cast : (dn n : ℝ) = ((jn n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
        dsimp only [dn, dyadicGrid]; push_cast; rfl
      rw [Rat.cast_sub, hdn_cast, one_div_pow]
      have hmul : ((q : ℝ) - ((jn n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) < 1 := by
        field_simp [h2.ne']; linarith
      have hpow : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [← hpow]
      exact (le_div_iff₀ h2).mpr hmul.le
    -- Second moment: ∫⁻ f, ofReal ((f q - f (dn n))^2) = ofReal (q - dn n) ≤ ofReal ((1/2)^n)
    have hsq_int : ∀ n : ℕ,
        ∫⁻ f : Path, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ)) ∂ν ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro n
      have hlaw := criticalLaw_gaussian_increment hα hC (hdn_nn n) (hdn_le_q n)
      let v : ℝ≥0 := ⟨((q - dn n : ℚ) : ℝ), by exact_mod_cast sub_nonneg.mpr (hdn_le_q n)⟩
      have hmeas : Measurable (fun f : Path => f q - f (dn n)) :=
        (measurable_pi_apply q).sub (measurable_pi_apply (dn n))
      have hchange : ∫⁻ f : Path, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ)) ∂ν =
          ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 : ℕ)) ∂(gaussianReal 0 v) := by
        rw [← hlaw]
        exact (lintegral_map (measurable_id.pow_const 2 |>.ennreal_ofReal) hmeas).symm
      rw [hchange]
      have hint2 : Integrable (fun x : ℝ => x ^ (2 : ℕ)) (gaussianReal 0 v) := by
        have hmem := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 2
        simpa using hmem.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => sq_nonneg x)]
      have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
      simp only [sub_zero] at hvar
      rw [hvar]
      exact ENNReal.ofReal_le_ofReal (hq_sub_dn n)
    -- Tonelli: ∫⁻ f, ∑' n, ofReal ((f q - f (dn n))^2) < ∞
    have htsum_fin : ∫⁻ f : Path, ∑' n : ℕ, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ)) ∂ν < ∞ := by
      rw [lintegral_tsum (fun n =>
        (((measurable_pi_apply q).sub (measurable_pi_apply (dn n))).pow_const 2).ennreal_ofReal.aemeasurable)]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hsq_int) ?_
      have hgeom : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) =
          ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      rw [hgeom]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ f ∂ν, ∑' n : ℕ, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ)) ≠ ∞ := by
      have hmeas_sum : Measurable (fun f : Path => ∑' n : ℕ, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ))) := by
        have : (fun f : Path => ∑' n : ℕ, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ))) =
            fun f : Path => ⨆ s : Finset ℕ, ∑ n ∈ s, ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ)) := by
          ext f; exact ENNReal.tsum_eq_iSup_sum
        rw [this]
        exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ =>
          (((measurable_pi_apply q).sub (measurable_pi_apply (dn n))).pow_const 2).ennreal_ofReal
      exact (ae_lt_top hmeas_sum htsum_fin.ne).mono fun _ h => h.ne
    filter_upwards [hae_fin, hC.2.1] with f hf_fin hf_bdd
    have hbdd_dyad : BddAbove (Set.range (fun n => dyadicMax n f)) := by
      refine ⟨supOnUnit f, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact dyadicMax_le_supOnUnit hf_bdd.2 n
    have htend0 : Tendsto (fun n => ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ))) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hf_fin
    have hsq_tend0 : Tendsto (fun n => (f q - f (dn n)) ^ (2 : ℕ)) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp htend0
      have heq : (fun n => (ENNReal.ofReal ((f q - f (dn n)) ^ (2 : ℕ))).toReal) =
          (fun n => (f q - f (dn n)) ^ (2 : ℕ)) := by
        ext n; exact ENNReal.toReal_ofReal (sq_nonneg _)
      simpa [Function.comp_def, heq] using h1
    have hfd_tend : Tendsto (fun n => f (dn n)) atTop (𝓝 (f q)) := by
      rw [Metric.tendsto_atTop] at hsq_tend0 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsq_tend0 (ε ^ (2 : ℕ)) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, abs_sub_comm]
      have h2 : |f q - f (dn n)| ^ (2 : ℕ) < ε ^ (2 : ℕ) := by simpa [sq_abs] using h1
      nlinarith [abs_nonneg (f q - f (dn n))]
    have hle_each : ∀ n, f (dn n) ≤ ⨆ m : ℕ, dyadicMax m f := fun n => by
      have h1 : f (dn n) ≤ dyadicMax n f :=
        Finset.le_sup' (f := fun k => f (dyadicGrid n k))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hjn_le n)))
      exact h1.trans (le_ciSup hbdd_dyad n)
    exact le_of_tendsto hfd_tend (Eventually.of_forall hle_each)
  -- Intersect over all countable q ∈ [0, 1] ∩ ℚ
  have hall_q : ∀ᵐ f ∂ν, ∀ q : ℚ, 0 ≤ q → q ≤ 1 → f q ≤ ⨆ n : ℕ, dyadicMax n f := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 ≤ q ∧ q ≤ 1
    · exact (hper_q q hq.1 hq.2).mono fun f hf _ _ => hf
    · exact ae_of_all _ fun f h0 h1 => absurd ⟨h0, h1⟩ hq
  filter_upwards [hall_q, hC.2.1] with f hq_le hf_bdd
  have hbdd_dyad : BddAbove (Set.range (fun n => dyadicMax n f)) := by
    refine ⟨supOnUnit f, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact dyadicMax_le_supOnUnit hf_bdd.2 n
  apply le_antisymm
  · unfold supOnUnit
    refine csSup_le ⟨f 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
    exact hq_le q hq0 hq1
  · exact ciSup_le fun n => dyadicMax_le_supOnUnit hf_bdd.2 n

end DyadicSupremum

section ReflectionPrinciple

/-- Discrete reflection principle for `α ≥ 2`: for every `x > 0`,
    `ν {f | x < supOnUnit f} = ν {f | x < |f 1|}`. -/
theorem supOnUnit_tail_eq_abs_gaussian {α : ℝ} {ν : Measure Path}
    (hα : 2 ≤ α) (hC : CriticalLaw α ν) {x : ℝ} (hx : 0 < x) :
    ν {f | x < supOnUnit f} = ν {f | x < |f 1|} := by
  haveI : IsProbabilityMeasure ν := hC.1
  have h1_law := criticalLaw_eval_one_gaussian hα hC
  -- First show ν {f | x < |f 1|} = 2 * ν {f | x < f 1}
  have habs_eq : ν {f | x < |f 1|} = 2 * ν {f | x < f 1} := by
    have hsplit : {f : Path | x < |f 1|} = {f : Path | x < f 1} ∪ {f : Path | x < -f 1} := by
      ext f; simp only [Set.mem_setOf_eq, Set.mem_union, lt_abs]
    have hdisj : Disjoint {f : Path | x < f 1} {f : Path | x < -f 1} := by
      rw [Set.disjoint_left]; intro f h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; linarith
    have hneg_eq : ν {f | x < -f 1} = ν {f | x < f 1} := by
      have hmap_neg : ν.map (fun f : Path => -f 1) = gaussianReal 0 1 := by
        have hcomp : (fun f : Path => -f 1) = Neg.neg ∘ (fun f : Path => f 1) := rfl
        rw [hcomp, ← Measure.map_map (μ := ν) measurable_neg (measurable_pi_apply (1 : ℚ)), h1_law,
          gaussianReal_map_neg, neg_zero]
      have ha : ν {f | x < -f 1} = (ν.map (fun f : Path => -f 1)) (Set.Ioi x) :=
        (Measure.map_apply (measurable_pi_apply 1).neg measurableSet_Ioi).symm
      have hb : ν {f | x < f 1} = (ν.map (fun f : Path => f 1)) (Set.Ioi x) :=
        (Measure.map_apply (measurable_pi_apply 1) measurableSet_Ioi).symm
      rw [ha, hb, hmap_neg, h1_law]
    rw [hsplit, measure_union hdisj ((measurable_pi_apply 1).neg measurableSet_Ioi), hneg_eq, two_mul]
  -- Next establish the discrete reflection bounds at dyadic level n for any ε > 0:
  -- 2 * ν {f | x + ε < f 1} - 2 * 2^n * exp(-2^n * ε^2 / 2) ≤ ν {f | x < dyadicMax n f} ≤ 2 * ν {f | x < f 1}
  have hdyad_bounds : ∀ (n : ℕ),
      ν {f | x < dyadicMax n f} ≤ 2 * ν {f | x < f 1} ∧
      ∀ ε : ℝ, 0 < ε →
        2 * ν {f | x + ε < f 1} ≤
          ν {f | x < dyadicMax n f} +
            2 * ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) := by
    intro n
    set N : ℕ := 2 ^ n
    have hN_pos : 0 < N := pow_pos (by norm_num) n
    let pts : Fin (N + 1) → ℚ := fun i => dyadicGrid n i.1
    have hpts_mono : StrictMono pts := by
      intro i j hij
      dsimp only [pts, dyadicGrid]
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
    have hpts_0 : 0 ≤ pts 0 := by simp [pts, dyadicGrid]
    let X : Fin N → Path → ℝ := fun i f => f (pts i.succ) - f (pts i.castSucc)
    have hX_indep : iIndepFun X ν := hC.2.2.2 N pts hpts_mono hpts_0
    have hX_meas : ∀ i : Fin N, Measurable (X i) := fun i =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    let S : ℕ → Path → ℝ := fun k f => f (dyadicGrid n k) - f 0
    have hS_sum : ∀ (k : ℕ) (hk : k ≤ N) (f : Path),
        S k f = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), X i f := by
      intro k hk f
      induction k with
      | zero => simp [S, dyadicGrid]
      | succ k ih =>
        have hk' : k < N := hk
        have hsplit : Finset.univ.filter (fun i : Fin N => i.1 < k + 1) =
            insert ⟨k, hk'⟩ (Finset.univ.filter (fun i : Fin N => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp), ← ih (Nat.le_of_succ_le hk)]
        simp only [S, X, pts, Fin.val_succ, Fin.val_castSucc]
        ring
    -- Remaining increment R k f = f 1 - f (k / N) = ∑_{i ≥ k} X i f
    let R : ℕ → Path → ℝ := fun k f => f 1 - f (dyadicGrid n k)
    have hR_sum : ∀ (k : ℕ) (hk : k ≤ N) (f : Path),
        R k f = ∑ i ∈ Finset.univ.filter (fun i : Fin N => k ≤ i.1), X i f := by
      intro k hk f
      have h1_eq : (1 : ℚ) = dyadicGrid n N := by
        unfold dyadicGrid; exact (div_self (by positivity : ((N : ℕ) : ℚ) ≠ 0)).symm
      have hcompl : Finset.univ.filter (fun i : Fin N => k ≤ i.1) =
          Finset.univ \ Finset.univ.filter (fun i : Fin N => i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
      have hsub : Finset.univ.filter (fun i : Fin N => i.1 < k) ⊆ Finset.univ := Finset.subset_univ _
      rw [hcompl, Finset.sum_sdiff_eq_sub hsub]
      have htot := hS_sum N le_rfl f
      have hfil_univ : Finset.univ.filter (fun i : Fin N => i.1 < N) = Finset.univ := by
        ext i; simp
      rw [hfil_univ] at htot
      rw [← htot, ← hS_sum k hk f]
      simp only [R, S, h1_eq]
      ring
    -- First-passage event Tau k = {f | (∀ j < k, S j f ≤ x) ∧ x < S k f} for 1 ≤ k ≤ N
    let Tau : ℕ → Set Path := fun k => {f | (∀ j < k, S j f ≤ x) ∧ x < S k f}
    have hTau_meas : ∀ k, MeasurableSet (Tau k) := fun k => by
      have heq : Tau k = (⋂ j : ℕ, ⋂ (_ : j < k), {f : Path | S j f ≤ x}) ∩ {f : Path | x < S k f} := by
        ext f; simp [Tau]
      rw [heq]
      refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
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
    -- For 1 ≤ k < N, Tau k and {f | 0 < R k f} are independent and ν {0 < R k} = 2⁻¹
    have hTau_indep : ∀ k : ℕ, 1 ≤ k → k < N →
        ν (Tau k ∩ {f | 0 < R k f}) = ν (Tau k) * (2 : ℝ≥0∞)⁻¹ := by
      intro k _ hkN
      let A_set : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < k)
      let B_set : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => k ≤ i.1)
      have hdisj_AB : Disjoint A_set B_set := by
        rw [Finset.disjoint_left]; intro i hiA hiB
        simp only [A_set, B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
        omega
      have hind := hX_indep.indepFun_finset A_set B_set hdisj_AB hX_meas
      -- Express Tau k as preimage under φ_A (f) = (fun i : A_set => X i f)
      let U_A : Set (A_set → ℝ) :=
        {y | (∀ j < k, ∑ i : A_set, (if i.1.1 < j then y i else 0) ≤ x) ∧
             x < ∑ i : A_set, y i}
      have hUA_meas : MeasurableSet U_A := by
        have hUA_eq : U_A = (⋂ j : ℕ, ⋂ (_ : j < k),
            {y : A_set → ℝ | (∑ i : A_set, (if i.1.1 < j then y i else 0)) ≤ x}) ∩
            {y : A_set → ℝ | x < ∑ i : A_set, y i} := by
          ext y; simp [U_A]
        rw [hUA_eq]
        refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_).inter ?_
        · refine measurableSet_le ?_ measurable_const
          exact Finset.measurable_sum Finset.univ fun i _ =>
            if h : i.1.1 < j then by simpa [h] using measurable_pi_apply i else by simp [h]
        · exact measurableSet_lt measurable_const
            (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      have hTau_pre : Tau k = (fun f (i : A_set) => X i f) ⁻¹' U_A := by
        ext f
        simp only [Tau, Set.mem_preimage, U_A, Set.mem_setOf_eq]
        have hsum_j : ∀ j ≤ k, ∑ i : A_set, (if i.1.1 < j then X i f else 0) = S j f := by
          intro j hjk
          rw [hS_sum j (hjk.trans hkN.le) f]
          rw [Finset.sum_coe_sort A_set (fun i => if i.1 < j then X i f else 0)]
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp only [A_set, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hsum_k : ∑ i : A_set, X i f = S k f := by
          rw [hS_sum k hkN.le f, Finset.sum_coe_sort A_set (fun i => X i f)]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun j hj => by rw [hsum_j j hj.le]; exact h1 j hj, by rw [hsum_k]; exact h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun j hj => by rw [← hsum_j j hj.le]; exact h1 j hj, by rw [← hsum_k]; exact h2⟩
      -- Express {0 < R k} as preimage under φ_B (f) = (fun i : B_set => X i f)
      let U_B : Set (B_set → ℝ) := {y | 0 < ∑ i : B_set, y i}
      have hUB_meas : MeasurableSet U_B :=
        measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      have hR_pre : {f | 0 < R k f} = (fun f (i : B_set) => X i f) ⁻¹' U_B := by
        ext f
        simp only [Set.mem_preimage, U_B, Set.mem_setOf_eq]
        rw [hR_sum k hkN.le f, Finset.sum_coe_sort B_set (fun i => X i f)]
      rw [hTau_pre, hR_pre, hind.measure_inter_preimage_eq_mul _ _ hUA_meas hUB_meas, ← hTau_pre, ← hR_pre]
      congr 1
      -- Compute ν {f | 0 < R k f} = 2⁻¹
      have hdk_mem := dyadicGrid_mem_Icc hkN.le
      have hR_law := criticalLaw_gaussian_increment hα hC hdk_mem.1 hdk_mem.2
      have hv_pos : (0 : ℝ) < ((1 - dyadicGrid n k : ℚ) : ℝ) := by
        have hlt : dyadicGrid n k < 1 := by
          unfold dyadicGrid
          exact (div_lt_one (by positivity : (0 : ℚ) < ((N : ℕ) : ℚ))).mpr (by exact_mod_cast hkN)
        exact_mod_cast sub_pos.mpr hlt
      let v : ℝ≥0 := ⟨((1 - dyadicGrid n k : ℚ) : ℝ), hv_pos.le⟩
      have hv_ne0 : v ≠ 0 := by
        intro hv0
        have h : ((1 - dyadicGrid n k : ℚ) : ℝ) = 0 := congrArg (fun z : ℝ≥0 => (z : ℝ)) hv0
        linarith
      have hmeas_R : ν {f | 0 < R k f} = (ν.map (R k)) (Set.Ioi 0) :=
        (Measure.map_apply ((measurable_pi_apply (1 : ℚ)).sub (measurable_pi_apply (dyadicGrid n k)))
          measurableSet_Ioi).symm
      rw [hmeas_R, hR_law]
      exact gaussianReal_Ioi_zero_eq_half hv_ne0
    -- Relating {x < dyadicMax n f} with ⋃ k ∈ Icc 1 N, Tau k (up to f 0 = 0 a.s.)
    have hf0_null : ν {f | f 0 ≠ 0} = 0 := ae_iff.mp (hC.2.1.mono fun _ h => h.1)
    have hM_eq_union : ν {f | x < dyadicMax n f} = ∑ k ∈ Finset.Icc 1 N, ν (Tau k) := by
      have hsub1 : {f | x < dyadicMax n f} ⊆ (⋃ k ∈ Finset.Icc 1 N, Tau k) ∪ {f | f 0 ≠ 0} := by
        intro f hf
        by_cases h0 : f 0 = 0
        · left
          have hex : ∃ k ∈ Finset.range (N + 1), x < S k f := by
            have hf' : x < (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
                (fun j => f (dyadicGrid n j)) := hf
            obtain ⟨k, hk, hfk⟩ := (Finset.lt_sup'_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).mp hf'
            exact ⟨k, hk, by simpa [S, h0] using hfk⟩
          classical
          have hex' : ∃ k, k ≤ N ∧ x < S k f := by
            obtain ⟨k, hk, hfk⟩ := hex; exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hfk⟩
          set k₀ := Nat.find hex'
          have hk₀ := Nat.find_spec hex'
          change k₀ ≤ N ∧ x < S k₀ f at hk₀
          have hk₀_pos : 1 ≤ k₀ := by
            by_contra h
            have hzero : k₀ = 0 := by omega
            have := hk₀.2
            rw [hzero] at this
            simp only [S, dyadicGrid, Nat.cast_zero, zero_div, sub_self] at this
            linarith
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk₀_pos, hk₀.1⟩) ⟨fun j hj => ?_, hk₀.2⟩
          by_contra hgt
          push Not at hgt
          exact Nat.find_min hex' hj ⟨hj.le.trans hk₀.1, hgt⟩
        · right; exact h0
      have hsub2 : (⋃ k ∈ Finset.Icc 1 N, Tau k) ⊆ {f | x < dyadicMax n f} ∪ {f | f 0 ≠ 0} := by
        intro f hf
        by_cases h0 : f 0 = 0
        · left
          obtain ⟨k, hk, hTau⟩ := Set.mem_iUnion₂.mp hf
          have hk_mem : k ∈ Finset.range (N + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
          have hfk : x < f (dyadicGrid n k) := by simpa [S, h0] using hTau.2
          exact lt_of_lt_of_le hfk (Finset.le_sup' (f := fun j => f (dyadicGrid n j)) hk_mem)
        · right; exact h0
      have h1 : ν {f | x < dyadicMax n f} ≤ ν (⋃ k ∈ Finset.Icc 1 N, Tau k) := by
        calc
          ν {f | x < dyadicMax n f}
              ≤ ν ((⋃ k ∈ Finset.Icc 1 N, Tau k) ∪ {f | f 0 ≠ 0}) := measure_mono hsub1
          _ ≤ ν (⋃ k ∈ Finset.Icc 1 N, Tau k) + ν {f | f 0 ≠ 0} := measure_union_le _ _
          _ = ν (⋃ k ∈ Finset.Icc 1 N, Tau k) := by rw [hf0_null, add_zero]
      have h2 : ν (⋃ k ∈ Finset.Icc 1 N, Tau k) ≤ ν {f | x < dyadicMax n f} := by
        calc
          ν (⋃ k ∈ Finset.Icc 1 N, Tau k)
              ≤ ν ({f | x < dyadicMax n f} ∪ {f | f 0 ≠ 0}) := measure_mono hsub2
          _ ≤ ν {f | x < dyadicMax n f} + ν {f | f 0 ≠ 0} := measure_union_le _ _
          _ = ν {f | x < dyadicMax n f} := by rw [hf0_null, add_zero]
      rw [le_antisymm h1 h2, measure_biUnion_finset hTau_disj (fun k _ => hTau_meas k)]
    constructor
    · -- Part 1: ν {x < dyadicMax n} ≤ 2 * ν {x < f 1}
      have hhalf_le : (∑ k ∈ Finset.Icc 1 N, ν (Tau k)) * (2 : ℝ≥0∞)⁻¹ ≤ ν {f | x < f 1} := by
        rw [Finset.sum_mul]
        -- Each Tau k ∩ {0 < R k} (for k < N) and Tau N (for k = N) are pairwise disjoint subsets of {x < f 1} ∪ {f 0 ≠ 0}
        let E : ℕ → Set Path := fun k => if k < N then Tau k ∩ {f | 0 < R k f} else Tau k
        have hE_sub : ∀ k ∈ Finset.Icc 1 N, E k ⊆ Tau k := fun k _ => by
          dsimp only [E]; split_ifs; exact Set.inter_subset_left; exact le_rfl
        have hE_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ) E := by
          intro a ha b hb hab
          exact (hTau_disj ha hb hab).mono (hE_sub a ha) (hE_sub b hb)
        have hE_meas : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (E k) := fun k _ => by
          dsimp only [E]; split_ifs
          · exact (hTau_meas k).inter (measurableSet_lt measurable_const
              ((measurable_pi_apply (1 : ℚ)).sub (measurable_pi_apply (dyadicGrid n k))))
          · exact hTau_meas k
        have hE_in : (⋃ k ∈ Finset.Icc 1 N, E k) ⊆ {f | x < f 1} ∪ {f | f 0 ≠ 0} := by
          intro f hf
          by_cases h0 : f 0 = 0
          · left
            obtain ⟨k, hk, hfE⟩ := Set.mem_iUnion₂.mp hf
            have hk_le := (Finset.mem_Icc.mp hk).2
            dsimp only [E] at hfE
            split_ifs at hfE with hlt
            · have h1 : x < f (dyadicGrid n k) := by simpa [S, h0] using hfE.1.2
              have h2 : 0 < f 1 - f (dyadicGrid n k) := hfE.2
              show x < f 1; linarith
            · have hkN : k = N := by omega
              subst hkN
              have h1_eq : dyadicGrid n N = 1 := by
                unfold dyadicGrid; exact div_self (by positivity : ((N : ℕ) : ℚ) ≠ 0)
              simpa [S, h0, h1_eq] using hfE.2
          · right; exact h0
        have hterm : ∀ k ∈ Finset.Icc 1 N, ν (Tau k) * (2 : ℝ≥0∞)⁻¹ ≤ ν (E k) := by
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          dsimp only [E]
          split_ifs with hlt
          · exact (hTau_indep k hk1 hlt).ge
          · calc
              ν (Tau k) * (2 : ℝ≥0∞)⁻¹ ≤ ν (Tau k) * 1 :=
                mul_le_mul_right (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) _
              _ = ν (Tau k) := mul_one _
        calc
          ∑ k ∈ Finset.Icc 1 N, ν (Tau k) * (2 : ℝ≥0∞)⁻¹
              ≤ ∑ k ∈ Finset.Icc 1 N, ν (E k) := Finset.sum_le_sum hterm
          _ = ν (⋃ k ∈ Finset.Icc 1 N, E k) :=
                (measure_biUnion_finset hE_disj hE_meas).symm
          _ ≤ ν ({f | x < f 1} ∪ {f | f 0 ≠ 0}) := measure_mono hE_in
          _ ≤ ν {f | x < f 1} + ν {f | f 0 ≠ 0} := measure_union_le _ _
          _ = ν {f | x < f 1} := by rw [hf0_null, add_zero]
      rw [hM_eq_union]
      have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
      calc
        ∑ k ∈ Finset.Icc 1 N, ν (Tau k)
            = 2 * ((∑ k ∈ Finset.Icc 1 N, ν (Tau k)) * (2 : ℝ≥0∞)⁻¹) := by
              rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, mul_one]
        _ ≤ 2 * ν {f | x < f 1} := mul_le_mul_right hhalf_le 2
    · -- Part 2: 2 * ν {x + ε < f 1} ≤ ν {x < dyadicMax n} + 2 * N * exp(-N * ε^2 / 2)
      intro ε hε
      have hcover : {f | x + ε < f 1} ⊆
          (⋃ i : Fin N, {f | ε < X i f}) ∪
          (⋃ k ∈ Finset.Ico 1 N, Tau k ∩ {f | 0 < R k f}) ∪
          {f | f 0 ≠ 0} := by
        intro f hf
        by_cases h0 : f 0 = 0
        · by_cases hbig : ∃ i : Fin N, ε < X i f
          · exact Or.inl (Or.inl (Set.mem_iUnion.mpr hbig))
          · push Not at hbig
            left; right
            have h1_eq : dyadicGrid n N = 1 := by
              unfold dyadicGrid; exact div_self (by positivity : ((N : ℕ) : ℚ) ≠ 0)
            have hex : ∃ k, k ≤ N ∧ x < S k f :=
              ⟨N, le_rfl, by simp only [S, h1_eq, h0, sub_zero]; linarith [show x + ε < f 1 from hf]⟩
            classical
            set k₀ := Nat.find hex
            have hk₀ := Nat.find_spec hex
            change k₀ ≤ N ∧ x < S k₀ f at hk₀
            have hk₀_pos : 1 ≤ k₀ := by
              by_contra h
              have hzero : k₀ = 0 := by omega
              have := hk₀.2; rw [hzero] at this
              simp only [S, dyadicGrid, Nat.cast_zero, zero_div, sub_self] at this; linarith
            have hk₀_prev : S (k₀ - 1) f ≤ x := by
              by_contra hgt; push Not at hgt
              exact Nat.find_min hex (by omega : k₀ - 1 < k₀) ⟨by omega, hgt⟩
            have hk₀_step : S k₀ f - S (k₀ - 1) f ≤ ε := by
              have hle := hbig ⟨k₀ - 1, by omega⟩
              have heq : S k₀ f - S (k₀ - 1) f = X ⟨k₀ - 1, by omega⟩ f := by
                simp only [S, X, pts, Fin.val_succ, Fin.val_castSucc, Nat.sub_add_cancel hk₀_pos]
                ring
              linarith
            have hSk₀_lt : S k₀ f < f 1 := by
              have : x + ε < f 1 := hf
              linarith
            have hk₀_lt_N : k₀ < N := by
              by_contra hge
              have hkN : k₀ = N := by omega
              rw [hkN] at hSk₀_lt
              simp only [S, h1_eq, h0, sub_zero] at hSk₀_lt
              linarith
            refine Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk₀_pos, hk₀_lt_N⟩) ⟨⟨fun j hj => ?_, hk₀.2⟩, ?_⟩
            · by_contra hgt; push Not at hgt
              exact Nat.find_min hex hj ⟨hj.le.trans hk₀.1, hgt⟩
            · show 0 < f 1 - f (dyadicGrid n k₀)
              simp only [S, h0, sub_zero] at hSk₀_lt
              linarith
        · exact Or.inr h0
      -- Bound ν {ε < X i} ≤ exp(-N * ε^2 / 2) via Chernoff + mgf_gaussianReal
      have hX_tail : ∀ i : Fin N,
          ν {f | ε < X i f} ≤ ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) := by
        intro i
        have hlaw_i := criticalLaw_gaussian_increment hα hC (a := pts i.castSucc) (b := pts i.succ)
          (dyadicGrid_mem_Icc (Nat.le_of_lt i.2)).1
          (by
            dsimp only [pts, dyadicGrid]
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) (by positivity))
        have hv_eq : ((pts i.succ - pts i.castSucc : ℚ) : ℝ) = 1 / ((N : ℕ) : ℝ) := by
          dsimp only [pts, dyadicGrid]
          rw [Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
            Rat.cast_natCast]
          have hN0 : ((N : ℕ) : ℝ) ≠ 0 := by positivity
          have h2n : ((2 ^ n : ℕ) : ℝ) = ((N : ℕ) : ℝ) := rfl
          rw [h2n, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          field_simp [hN0]; ring
        let v_i : ℝ≥0 := ⟨((pts i.succ - pts i.castSucc : ℚ) : ℝ), by rw [hv_eq]; positivity⟩
        let t : ℝ := ((N : ℕ) : ℝ) * ε
        have ht_pos : 0 < t := by positivity
        have hmarkov : ENNReal.ofReal (Real.exp (t * ε)) * ν {f | ε < X i f} ≤
            ∫⁻ f, ENNReal.ofReal (Real.exp (t * X i f)) ∂ν := by
          have hsub : {f | ε < X i f} ⊆
              {f | ENNReal.ofReal (Real.exp (t * ε)) ≤ ENNReal.ofReal (Real.exp (t * X i f))} := by
            intro f hf
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hf) ht_pos.le))
          exact (mul_le_mul_right (measure_mono hsub) _).trans
            (mul_meas_ge_le_lintegral (((measurable_const.mul (hX_meas i)).exp).ennreal_ofReal) _)
        have hmgf_eq : ∫⁻ f, ENNReal.ofReal (Real.exp (t * X i f)) ∂ν =
            ENNReal.ofReal (Real.exp ((v_i : ℝ) * t ^ (2 : ℕ) / 2)) := by
          have hchange : ∫⁻ f, ENNReal.ofReal (Real.exp (t * X i f)) ∂ν =
              ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (t * y)) ∂(gaussianReal 0 v_i) := by
            rw [← hlaw_i]
            exact (lintegral_map ((measurable_const.mul measurable_id).exp).ennreal_ofReal (hX_meas i)).symm
          rw [hchange, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
            (ae_of_all _ fun _ => (Real.exp_pos _).le)]
          have hmgf := mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v_i)
          have hval : mgf id (gaussianReal 0 v_i) t = Real.exp (0 * t + (v_i : ℝ) * t ^ (2 : ℕ) / 2) := by
            rw [hmgf]
          simp only [mgf, id_eq, zero_mul, zero_add] at hval
          rw [hval]
        rw [hmgf_eq] at hmarkov
        have hpos : ENNReal.ofReal (Real.exp (t * ε)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        calc
          ν {f | ε < X i f}
              = (ENNReal.ofReal (Real.exp (t * ε)))⁻¹ *
                  (ENNReal.ofReal (Real.exp (t * ε)) * ν {f | ε < X i f}) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal (Real.exp (t * ε)))⁻¹ *
                ENNReal.ofReal (Real.exp ((v_i : ℝ) * t ^ (2 : ℕ) / 2)) :=
                mul_le_mul_right hmarkov _
          _ = ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) := by
                rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
                  ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
                  ← Real.exp_neg, ← Real.exp_add]
                congr 2
                have hvi : (v_i : ℝ) = 1 / ((N : ℕ) : ℝ) := hv_eq
                have hN0 : ((N : ℕ) : ℝ) ≠ 0 := by positivity
                dsimp only [t]; rw [hvi]; field_simp [hN0]; ring
      have hunion_X : ν (⋃ i : Fin N, {f | ε < X i f}) ≤
          ((N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) := by
        calc
          ν (⋃ i : Fin N, {f | ε < X i f})
              ≤ ∑ i : Fin N, ν {f | ε < X i f} := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin N, ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) :=
                Finset.sum_le_sum fun i _ => hX_tail i
          _ = ((N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) := by
                simp [Finset.sum_const]
      have hunion_Tau : ν (⋃ k ∈ Finset.Ico 1 N, Tau k ∩ {f | 0 < R k f}) ≤
          ν {f | x < dyadicMax n f} * (2 : ℝ≥0∞)⁻¹ := by
        calc
          ν (⋃ k ∈ Finset.Ico 1 N, Tau k ∩ {f | 0 < R k f})
              ≤ ∑ k ∈ Finset.Ico 1 N, ν (Tau k ∩ {f | 0 < R k f}) := measure_biUnion_finset_le _ _
          _ = ∑ k ∈ Finset.Ico 1 N, ν (Tau k) * (2 : ℝ≥0∞)⁻¹ :=
                Finset.sum_congr rfl fun k hk =>
                  hTau_indep k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
          _ ≤ ∑ k ∈ Finset.Icc 1 N, ν (Tau k) * (2 : ℝ≥0∞)⁻¹ :=
                Finset.sum_le_sum_of_subset (Finset.Ico_subset_Icc_self)
          _ = ν {f | x < dyadicMax n f} * (2 : ℝ≥0∞)⁻¹ := by
                rw [← Finset.sum_mul, hM_eq_union]
      have hcomb : ν {f | x + ε < f 1} ≤
          ((N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) +
          ν {f | x < dyadicMax n f} * (2 : ℝ≥0∞)⁻¹ := by
        calc
          ν {f | x + ε < f 1}
              ≤ ν ((⋃ i : Fin N, {f | ε < X i f}) ∪
                   (⋃ k ∈ Finset.Ico 1 N, Tau k ∩ {f | 0 < R k f}) ∪
                   {f | f 0 ≠ 0}) := measure_mono hcover
          _ ≤ ν ((⋃ i : Fin N, {f | ε < X i f}) ∪
                   (⋃ k ∈ Finset.Ico 1 N, Tau k ∩ {f | 0 < R k f})) + ν {f | f 0 ≠ 0} :=
                measure_union_le _ _
          _ ≤ ν (⋃ i : Fin N, {f | ε < X i f}) +
                ν (⋃ k ∈ Finset.Ico 1 N, Tau k ∩ {f | 0 < R k f}) := by
                rw [hf0_null, add_zero]; exact measure_union_le _ _
          _ ≤ _ := add_le_add hunion_X hunion_Tau
      have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
      calc
        2 * ν {f | x + ε < f 1}
            ≤ 2 * (((N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) +
                ν {f | x < dyadicMax n f} * (2 : ℝ≥0∞)⁻¹) := mul_le_mul_right hcomb 2
        _ = 2 * ((N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) +
              ν {f | x < dyadicMax n f} := by
              rw [mul_add, mul_assoc]
              congr 1
              rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, mul_one]
        _ = ν {f | x < dyadicMax n f} +
              2 * ((N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((N : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) :=
              add_comm _ _
  -- Pass to the limit n → ∞
  have hsup_eq_iSup : ν {f | x < supOnUnit f} = ⨆ n : ℕ, ν {f | x < dyadicMax n f} := by
    have hae_iff : ∀ᵐ f ∂ν, (x < supOnUnit f) ↔ (∃ n : ℕ, x < dyadicMax n f) := by
      filter_upwards [supOnUnit_eq_iSup_dyadic_ae_gaussian hα hC, hC.2.1] with f hsup hbdd
      have hbdd_dyad : BddAbove (Set.range (fun n => dyadicMax n f)) := by
        refine ⟨supOnUnit f, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact dyadicMax_le_supOnUnit hbdd.2 n
      rw [hsup, lt_ciSup_iff hbdd_dyad]
    have hmeas_eq : ν {f | x < supOnUnit f} = ν (⋃ n : ℕ, {f | x < dyadicMax n f}) := by
      refine measure_congr ?_
      filter_upwards [hae_iff] with f hf
      change (x < supOnUnit f) = (f ∈ ⋃ n : ℕ, {f | x < dyadicMax n f})
      simpa [Set.mem_iUnion] using propext hf
    rw [hmeas_eq]
    exact Monotone.measure_iUnion fun m n hmn f hf => lt_of_lt_of_le hf (dyadicMax_mono f hmn)
  rw [habs_eq, hsup_eq_iSup]
  apply le_antisymm
  · exact iSup_le fun n => (hdyad_bounds n).1
  · -- Show 2 * ν {x + ε < f 1} ≤ ⨆ n, ν {x < dyadicMax n} for every ε > 0, then let ε ↓ 0
    have hfor_eps : ∀ ε : ℝ, 0 < ε → 2 * ν {f | x + ε < f 1} ≤ ⨆ n : ℕ, ν {f | x < dyadicMax n f} := by
      intro ε hε
      have hlim0 : Tendsto (fun n : ℕ =>
          2 * ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)))
          atTop (𝓝 0) := by
        have hreal0 : Tendsto (fun n : ℕ =>
            2 * ((2 ^ n : ℕ) : ℝ) * Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2))
            atTop (𝓝 0) := by
          have hc : 0 < ε ^ (2 : ℕ) / 2 := by positivity
          have hdom : Tendsto (fun n : ℕ => 2 * (8 / (ε ^ (2 : ℕ) ^ (2 : ℕ))) * (1 / ((2 ^ n : ℕ) : ℝ)))
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) := by
              have : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
                tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
              have hdiv := tendsto_const_nhds (x := (1 : ℝ)).div_atTop this
              simpa [Nat.cast_pow] using hdiv
            have h2 := h1.const_mul (2 * (8 / (ε ^ (2 : ℕ) ^ (2 : ℕ))))
            rwa [mul_zero] at h2
          refine squeeze_zero (fun n => by positivity) (fun n => ?_) hdom
          set u : ℝ := ((2 ^ n : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 2)
          have hu_pos : 0 < u := by positivity
          have hfac := Real.pow_div_factorial_le_exp u hu_pos.le 2
          have hexp_le : Real.exp (-u) ≤ 2 / u ^ (2 : ℕ) := by
            rw [Real.exp_neg]
            have h1 := inv_anti₀ (div_pos (pow_pos hu_pos 2) (by norm_num : (0 : ℝ) < (Nat.factorial 2 : ℝ))) hfac
            simpa [Nat.factorial] using h1
          have harg : -((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2 = -u := by dsimp [u]; ring
          rw [harg]
          calc
            2 * ((2 ^ n : ℕ) : ℝ) * Real.exp (-u)
                ≤ 2 * ((2 ^ n : ℕ) : ℝ) * (2 / u ^ (2 : ℕ)) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = 2 * (8 / (ε ^ (2 : ℕ) ^ (2 : ℕ))) * (1 / ((2 ^ n : ℕ) : ℝ)) := by
                  have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
                  have hε0 : ε ≠ 0 := hε.ne'
                  dsimp only [u]; field_simp [h2n, hε0]; ring
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal0
        have heq : (fun n : ℕ => ENNReal.ofReal (2 * ((2 ^ n : ℕ) : ℝ) *
            Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2))) =
            (fun n : ℕ => 2 * ((2 ^ n : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2))) := by
          ext n
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        simpa [Function.comp_def, heq] using hcomp
      have hbound_n : ∀ n : ℕ, 2 * ν {f | x + ε < f 1} ≤
          (⨆ m : ℕ, ν {f | x < dyadicMax m f}) +
            2 * ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)) :=
        fun n => (hdyad_bounds n).2 ε hε |>.trans (add_le_add (le_iSup (fun m => ν {f | x < dyadicMax m f}) n) le_rfl)
      have hlim_rhs : Tendsto (fun n : ℕ =>
          (⨆ m : ℕ, ν {f | x < dyadicMax m f}) +
            2 * ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((2 ^ n : ℕ) : ℝ) * ε ^ (2 : ℕ) / 2)))
          atTop (𝓝 (⨆ m : ℕ, ν {f | x < dyadicMax m f})) := by
        simpa using tendsto_const_nhds.add hlim0
      exact ge_of_tendsto hlim_rhs (Eventually.of_forall hbound_n)
    -- Let ε = 1 / (m + 1) ↓ 0
    have hunion_eps : {f : Path | x < f 1} = ⋃ m : ℕ, {f : Path | x + 1 / ((m : ℝ) + 1) < f 1} := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hf
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hf)
        exact ⟨m, by linarith⟩
      · rintro ⟨m, hm⟩
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [hunion_eps, Monotone.measure_iUnion (fun m n hmn f hf => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      show x + 1 / ((n : ℝ) + 1) < f 1; linarith [show x + 1 / ((m : ℝ) + 1) < f 1 from hf])]
    rw [ENNReal.mul_iSup]
    exact iSup_le fun m => hfor_eps (1 / ((m : ℝ) + 1)) (by positivity)

/-- For `α ≥ 2`, `Mpower k q` is integrable and `criticalMoment ν k q` equals the `q`-th moment
    of `|N(0, 1)| / k`, which is strictly positive for all `k > 0, q > 0`. -/
theorem criticalMoment_gaussian_props {α k q : ℝ} {ν : Measure Path}
    (hα : 2 ≤ α) (hk : 0 < k) (hq : 0 < q) (hC : CriticalLaw α ν) :
    Integrable (Mpower k q) ν ∧
    criticalMoment ν k q = (∫ x : ℝ, (|x| / k) ^ q ∂(gaussianReal 0 1)) ∧
    0 < criticalMoment ν k q := by
  haveI : IsProbabilityMeasure ν := hC.1
  have h1_law := criticalLaw_eval_one_gaussian hα hC
  have hsup_ae := supOnUnit_eq_iSup_dyadic_ae_gaussian hα hC
  have hsup_aemeas : AEMeasurable supOnUnit ν :=
    (Measurable.iSup dyadicMax_measurable).aemeasurable.congr (hsup_ae.mono fun _ h => h.symm)
  have hsup_nn : 0 ≤ᵐ[ν] supOnUnit := by
    filter_upwards [hC.2.1] with f hf
    have h0 : f 0 ≤ supOnUnit f := le_csSup hf.2 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    show 0 ≤ supOnUnit f
    linarith [hf.1]
  have habs_nn : 0 ≤ᵐ[ν] (fun f : Path => |f 1|) := ae_of_all _ fun f => abs_nonneg _
  have habs_meas : Measurable (fun f : Path => |f 1|) := (measurable_pi_apply 1).abs
  -- Layercake identity: ∫⁻ f, ofReal (supOnUnit f ^ q) = ∫⁻ f, ofReal (|f 1| ^ q)
  have hlayer_eq : ∫⁻ f : Path, ENNReal.ofReal ((supOnUnit f) ^ q) ∂ν =
      ∫⁻ f : Path, ENNReal.ofReal (|f 1| ^ q) ∂ν := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν hsup_nn hsup_aemeas hq,
        lintegral_rpow_eq_lintegral_meas_lt_mul ν habs_nn habs_meas.aemeasurable hq]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [supOnUnit_tail_eq_abs_gaussian hα hC ht]
  -- Integrability of |x|^q under gaussianReal 0 1
  have habs_int_gauss : Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 1) := by
    set n : ℕ := Nat.ceil q
    have hqn : q ≤ (n : ℝ) := Nat.le_ceil q
    have hmem : MemLp id (n : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal (n : ℝ≥0)
    have hint_n : Integrable (fun x : ℝ => |x| ^ (n : ℝ)) (gaussianReal 0 1) := by
      have h1 := hmem.integrable_norm_rpow (by
        have : 0 < n := Nat.ceil_pos.mpr hq
        exact_mod_cast this.ne') ENNReal.coe_ne_top
      simpa [Real.norm_eq_abs] using h1
    refine ((integrable_const (1 : ℝ)).add hint_n).mono'
      (continuous_abs.measurable.pow_const q).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
    change |x| ^ q ≤ 1 + |x| ^ (n : ℝ)
    by_cases h1 : |x| ≤ 1
    · have : |x| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg x) h1 hq.le
      linarith [Real.rpow_nonneg (abs_nonneg x) (n : ℝ)]
    · push Not at h1
      have : |x| ^ q ≤ |x| ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hqn
      linarith
  have hMp_eq : ∀ᵐ f ∂ν, Mpower k q f = (k ^ q)⁻¹ * (supOnUnit f) ^ q := by
    filter_upwards [hsup_nn] with f hf
    unfold Mpower
    rw [Real.div_rpow hf hk.le, div_eq_inv_mul]
  have hMp_lint : ∫⁻ f : Path, ENNReal.ofReal (Mpower k q f) ∂ν =
      ENNReal.ofReal ((k ^ q)⁻¹ * ∫ x : ℝ, |x| ^ q ∂(gaussianReal 0 1)) := by
    have h1 : ∫⁻ f : Path, ENNReal.ofReal (Mpower k q f) ∂ν =
        ENNReal.ofReal ((k ^ q)⁻¹) * ∫⁻ f : Path, ENNReal.ofReal ((supOnUnit f) ^ q) ∂ν := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (hMp_eq.mono fun f hf => ?_)
      dsimp only
      rw [hf, ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hk.le q))]
    rw [h1, hlayer_eq]
    have hchange : ∫⁻ f : Path, ENNReal.ofReal (|f 1| ^ q) ∂ν =
        ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ q) ∂(gaussianReal 0 1) := by
      rw [← h1_law]
      exact (lintegral_map ((continuous_abs.measurable.pow_const q).ennreal_ofReal)
        (measurable_pi_apply 1)).symm
    rw [hchange, ← ofReal_integral_eq_lintegral_ofReal habs_int_gauss
        (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg x) q),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hk.le q))]
  have hMp_aemeas : AEStronglyMeasurable (Mpower k q) ν :=
    ((hsup_aemeas.div_const k).pow_const q).aestronglyMeasurable
  have hMp_nn : 0 ≤ᵐ[ν] Mpower k q :=
    hsup_nn.mono fun f hf => Real.rpow_nonneg (div_nonneg hf hk.le) q
  have hMp_int : Integrable (Mpower k q) ν := by
    refine ⟨hMp_aemeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hMp_nn, hMp_lint]
    exact ENNReal.ofReal_lt_top
  have hcm_eq : criticalMoment ν k q = ∫ x : ℝ, (|x| / k) ^ q ∂(gaussianReal 0 1) := by
    unfold criticalMoment
    have h1 : ENNReal.ofReal (∫ f, Mpower k q f ∂ν) =
        ENNReal.ofReal ((k ^ q)⁻¹ * ∫ x : ℝ, |x| ^ q ∂(gaussianReal 0 1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hMp_int hMp_nn, hMp_lint]
    have hnn1 : 0 ≤ ∫ f, Mpower k q f ∂ν := integral_nonneg_of_ae hMp_nn
    have hnn2 : 0 ≤ (k ^ q)⁻¹ * ∫ x : ℝ, |x| ^ q ∂(gaussianReal 0 1) :=
      mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hk.le q))
        (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) q)
    have h2 : ∫ f, Mpower k q f ∂ν = (k ^ q)⁻¹ * ∫ x : ℝ, |x| ^ q ∂(gaussianReal 0 1) := by
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at this
    rw [h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.div_rpow (abs_nonneg x) hk.le, div_eq_inv_mul]
  have hcm_pos : 0 < criticalMoment ν k q := by
    rw [hcm_eq]
    have hpos_set : 0 < gaussianReal 0 1 (Set.Ioi (1 : ℝ)) := by
      rw [gaussianReal_apply 0 one_ne_zero (Set.Ioi 1)]
      have hpos_int : 0 < ∫⁻ x in Set.Ioi (1 : ℝ), gaussianPDF 0 1 x := by
        rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 1)]
        have hsupp : Set.Ioi (1 : ℝ) ⊆ Function.support (gaussianPDF 0 1) := fun x _ =>
          (gaussianPDF_pos 0 one_ne_zero x).ne'
        have hvol : 0 < (volume.restrict (Set.Ioi (1 : ℝ))) (Set.Ioi 1) := by
          rw [Measure.restrict_apply_self, Real.volume_Ioi]; exact ENNReal.zero_lt_top
        exact lt_of_lt_of_le hvol (measure_mono hsupp)
      exact hpos_int
    have hlow : (1 / k) ^ q * (gaussianReal 0 1 (Set.Ioi (1 : ℝ))).toReal ≤
        ∫ x : ℝ, (|x| / k) ^ q ∂(gaussianReal 0 1) := by
      have hint_k : Integrable (fun x : ℝ => (|x| / k) ^ q) (gaussianReal 0 1) := by
        have : (fun x : ℝ => (|x| / k) ^ q) = fun x => (k ^ q)⁻¹ * |x| ^ q := by
          ext x; rw [Real.div_rpow (abs_nonneg x) hk.le, div_eq_inv_mul]
        rw [this]; exact habs_int_gauss.const_mul _
      have hsub_int := setIntegral_le_integral hint_k
        (ae_of_all _ fun x => Real.rpow_nonneg (div_nonneg (abs_nonneg x) hk.le) q)
        (s := Set.Ioi (1 : ℝ))
      have hconst_le : ∫ _ in Set.Ioi (1 : ℝ), (1 / k) ^ q ∂(gaussianReal 0 1) ≤
          ∫ x in Set.Ioi (1 : ℝ), (|x| / k) ^ q ∂(gaussianReal 0 1) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_k.integrableOn
          measurableSet_Ioi fun x hx => ?_
        have hx1 : (1 : ℝ) ≤ |x| := le_trans (le_of_lt hx) (le_abs_self x)
        exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hx1 hk.le) hq.le
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hconst_le
      exact hconst_le.trans hsub_int
    have htoReal_pos : 0 < (gaussianReal 0 1 (Set.Ioi (1 : ℝ))).toReal :=
      ENNReal.toReal_pos hpos_set.ne' (measure_ne_top _ _)
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by positivity) q) htoReal_pos) hlow
  exact ⟨hMp_int, hcm_eq, hcm_pos⟩

/-- Exact Foss boundary normalization: for `α ≥ 2` and any `ν` with `CriticalLaw α ν`,
    `criticalMoment ν 1 2 = 1`. -/
theorem criticalMoment_gaussian_one_two {α : ℝ} {ν : Measure Path}
    (hα : 2 ≤ α) (hC : CriticalLaw α ν) :
    criticalMoment ν 1 2 = 1 := by
  have h := (criticalMoment_gaussian_props hα (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2) hC).2.1
  rw [h]
  have heq : (fun x : ℝ => (|x| / 1) ^ (2 : ℝ)) = fun x : ℝ => x ^ (2 : ℕ) := by
    ext x
    rw [div_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [heq]
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

end ReflectionPrinciple

#print axioms criticalLaw_gaussian_increment
#print axioms criticalLaw_eval_one_gaussian
#print axioms supOnUnit_eq_iSup_dyadic_ae_gaussian
#print axioms supOnUnit_tail_eq_abs_gaussian
#print axioms criticalMoment_gaussian_props
#print axioms criticalMoment_gaussian_one_two

end

end FossHalfLoad
