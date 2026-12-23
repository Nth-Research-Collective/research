import CriticalQueueLimit
import CriticalMomentsStable
import LongAgesUpper

/-!
# Summation Over Age Ranges: Critical Ages, Band Bounds, and Scale Ratios (`paper/summation.tex`, Subsections 4.1–4.2)

Proves:
1. `K_int` (`\eqref{eq:kr}`) and Tonelli/layer-cake identity `K_int_zero_eq_criticalMoment` (`\eqref{eq:kzero}`),
   together with `K_int` convergence as `r ↓ 0`.
2. Critical-age Riemann convergence `critical_age_sum_limit`: `S_{n ≥ r T}(h) / H(T)^m → K_r(h)`.
3. Intermediate-band power bound `band_sum_upper` (`\eqref{eq:bandbound}`) and bounded-band variant
   for `p > 1` finiteness of `fluidCoefficient s k α (m + 1)`.
4. Scale comparison lemmas across all three regimes (`T / x → ∞`, `T * F(x) ≤ 1`, `B_0 = o(B_1)`
   for `p < 1`, `B_1 = o(B_0)` for `p > 1 ∧ m > 1`, and endpoint bounds `x H(x)^m = o(G)` and
   `T H(T)^m = o(G)` for `p = 1`), plus discrete-to-integral band comparison for `∑ H(n)^m`.
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section KIntegral

private lemma measurable_dyadicMax (n : ℕ) : Measurable (dyadicMax n) := by
  unfold dyadicMax
  have heq : (fun f : Path => (Finset.range (2 ^ n + 1)).sup' ⟨0, by simp⟩ fun j => f (dyadicGrid n j)) =
      (Finset.range (2 ^ n + 1)).sup' ⟨0, by simp⟩ fun j (f : Path) => f (dyadicGrid n j) :=
    funext fun f => (Finset.sup'_apply (⟨0, by simp⟩ : (Finset.range (2 ^ n + 1)).Nonempty)
      (fun j (g : Path) => g (dyadicGrid n j)) f).symm
  rw [heq]
  exact Finset.measurable_sup' (s := Finset.range (2 ^ n + 1)) (hs := ⟨0, by simp⟩)
    (f := fun j (f : Path) => f (dyadicGrid n j)) fun j _ => measurable_pi_apply _

private lemma tsum_indicator_range {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → ℕ} (hf : Function.Injective f) (g : ℕ → α) :
    (∑' n : ℕ, Set.indicator (Set.range f) g n) = ∑' d : ℕ, g (f d) := by
  rw [← tsum_subtype (Set.range f) g, ← Equiv.tsum_eq (Equiv.ofInjective f hf)]
  rfl

private lemma H_pow_intervalIntegrable {F : ℝ → ℝ} (hanti : Antitone F)
    (hF_nn : ∀ u, 0 ≤ F u) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => H F u ^ m) volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ m) volume a b :=
    (continuous_pow m).intervalIntegrable a b
  have hanti_Fm : AntitoneOn (fun u : ℝ => F u ^ m) (Set.uIcc a b) := fun u _ v _ huv =>
    pow_le_pow_left₀ (hF_nn v) (hanti huv) m
  have h2 : IntervalIntegrable (fun u : ℝ => F u ^ m) volume a b :=
    hanti_Fm.intervalIntegrable
  have hprod : IntervalIntegrable (fun u : ℝ => u ^ m * F u ^ m) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
    refine Integrable.of_bound
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h1 |>.aestronglyMeasurable.mul
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h2 |>.aestronglyMeasurable))
      (b ^ m * F a ^ m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_trans ha hu.1.le) m) (pow_nonneg (hF_nn u) m))]
    exact mul_le_mul (pow_le_pow_left₀ (le_trans ha hu.1.le) hu.2 m)
      (pow_le_pow_left₀ (hF_nn u) (hanti hu.1.le) m) (pow_nonneg (hF_nn u) m) (pow_nonneg (le_trans ha hab) m)
  exact hprod.congr (fun u _ => by unfold H; rw [mul_pow])

/-- The truncated critical-age integral `K_r(h)` from `paper/summation.tex` `\eqref{eq:kr}`. -/
def K_int (ν : Measure Path) (α : ℝ) (k : ℕ) (p h r : ℝ) : ℝ :=
  ∫ t in Set.Ioi r, t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / min α 2) * supOnUnit f}

/-- Almost sure equality `supOnUnit f = ⨆ n, dyadicMax n f` for any `CriticalLaw α ν` (`α > 1`). -/
lemma supOnUnit_eq_iSup_dyadic_ae_all {α : ℝ} {ν : Measure Path}
    (hα : 1 < α) (hC : CriticalLaw α ν) :
    ∀ᵐ f ∂ν, supOnUnit f = ⨆ n : ℕ, dyadicMax n f := by
  by_cases hα2 : α < 2
  · exact supOnUnit_eq_iSup_dyadic_ae_stable hα hα2 hC
  · exact supOnUnit_eq_iSup_dyadic_ae_gaussian (not_lt.mp hα2) hC

/-- Almost sure nonnegativity `0 ≤ supOnUnit f` under any `CriticalLaw α ν`. -/
lemma supOnUnit_nonneg_ae {α : ℝ} {ν : Measure Path} (hC : CriticalLaw α ν) :
    ∀ᵐ f ∂ν, 0 ≤ supOnUnit f := by
  filter_upwards [hC.2.1] with f hf
  have h0 : f 0 ≤ supOnUnit f := le_csSup hf.2 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  linarith [hf.1]

/-- Measurable proxy `M'(f) = ⨆ n, dyadicMax n f` (in `ℝ`, equal to `supOnUnit f` a.e.). -/
lemma aemeasurable_supOnUnit {α : ℝ} {ν : Measure Path} (hα : 1 < α) (hC : CriticalLaw α ν) :
    AEMeasurable supOnUnit ν := by
  haveI : IsProbabilityMeasure ν := hC.1
  have hmeas_d : ∀ n : ℕ, Measurable (dyadicMax n) := fun n => measurable_dyadicMax n
  have hmeas_sup : Measurable (fun f : Path => (⨆ n : ℕ, ENNReal.ofReal (dyadicMax n f)).toReal) :=
    (Measurable.iSup fun n => (hmeas_d n).ennreal_ofReal).ennreal_toReal
  refine hmeas_sup.aemeasurable.congr ?_
  filter_upwards [supOnUnit_eq_iSup_dyadic_ae_all hα hC, hC.2.1] with f hsup hf
  have h0 : 0 ≤ supOnUnit f := by
    unfold supOnUnit
    have := le_csSup hf.2 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩; linarith [hf.1]
  have hbdd : BddAbove (Set.range fun n : ℕ => dyadicMax n f) :=
    ⟨supOnUnit f, by rintro _ ⟨n, rfl⟩; exact dyadicMax_le_supOnUnit hf.2 n⟩
  have heq : (⨆ n : ℕ, ENNReal.ofReal (dyadicMax n f)) = ENNReal.ofReal (supOnUnit f) := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (dyadicMax_le_supOnUnit hf.2 n)
    · rw [hsup]
      by_cases hpos : 0 < ⨆ n : ℕ, dyadicMax n f
      · rw [ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun n => ENNReal.ofReal_le_ofReal (dyadicMax_le_supOnUnit hf.2 n)))]
        refine ciSup_le fun n => ?_
        have h1 : ENNReal.ofReal (dyadicMax n f) ≤ ⨆ m, ENNReal.ofReal (dyadicMax m f) :=
          le_iSup (fun m => ENNReal.ofReal (dyadicMax m f)) n
        have htop : (⨆ m, ENNReal.ofReal (dyadicMax m f)) ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (iSup_le fun m => ENNReal.ofReal_le_ofReal (dyadicMax_le_supOnUnit hf.2 m))
        have hto := ENNReal.toReal_mono htop h1
        rw [ENNReal.toReal_ofReal'] at hto
        exact (le_max_left _ _).trans hto
      · push Not at hpos
        rw [ENNReal.ofReal_eq_zero.mpr hpos]; exact bot_le
  rw [heq, ENNReal.toReal_ofReal h0]

/-- Tonelli/layer-cake identity (`paper/summation.tex`, `\eqref{eq:kzero}`):
    Whenever `Mpower k (d * p)` is `ν`-integrable, `K_0(h) = (1 / p) * h^(-d * p) * criticalMoment ν k (d * p)`
    and `K_r(h) → K_0(h)` as `r ↓ 0`. -/
theorem K_int_zero_eq_criticalMoment {α p h : ℝ} {k : ℕ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (hp : 0 < p) (hh : 0 < h)
    (hC : CriticalLaw α ν)
    (hint : Integrable (Mpower k (min α 2 * p)) ν) :
    let d := min α 2
    IntegrableOn (fun t : ℝ => t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f})
      (Set.Ioi (0 : ℝ)) volume ∧
    K_int ν α k p h 0 = (1 / p) * h ^ (-(d * p)) * criticalMoment ν k (d * p) ∧
    Tendsto (fun r : ℝ => K_int ν α k p h r) (𝓝[>] 0) (𝓝 (K_int ν α k p h 0)) := by
  haveI : IsProbabilityMeasure ν := hC.1
  set d : ℝ := min α 2
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkh_pos : 0 < (k : ℝ) * h := mul_pos hk_pos hh
  have hsup_ae := supOnUnit_eq_iSup_dyadic_ae_all hα hC
  -- Measurable nonnegative proxy M : Path → ℝ equal to supOnUnit a.e.
  let M : Path → ℝ := fun f => (⨆ n : ℕ, ENNReal.ofReal (dyadicMax n f)).toReal
  have hM_meas : Measurable M :=
    (Measurable.iSup fun n => (measurable_dyadicMax n).ennreal_ofReal).ennreal_toReal
  have hM_nn : ∀ f, 0 ≤ M f := fun _ => ENNReal.toReal_nonneg
  have hM_ae : ∀ᵐ f ∂ν, M f = supOnUnit f := by
    filter_upwards [hsup_ae, hC.2.1] with f hsup hf
    have h0 : 0 ≤ supOnUnit f := by
      unfold supOnUnit
      have := le_csSup hf.2 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩; linarith [hf.1]
    have htop : (⨆ n : ℕ, ENNReal.ofReal (dyadicMax n f)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun n => ENNReal.ofReal_le_ofReal (dyadicMax_le_supOnUnit hf.2 n))
    have heq : (⨆ n : ℕ, ENNReal.ofReal (dyadicMax n f)) = ENNReal.ofReal (supOnUnit f) := by
      apply le_antisymm
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (dyadicMax_le_supOnUnit hf.2 n)
      · rw [hsup]
        by_cases hpos : 0 < ⨆ n : ℕ, dyadicMax n f
        · rw [ENNReal.ofReal_le_iff_le_toReal htop]
          refine ciSup_le fun n => ?_
          have h1 := ENNReal.toReal_mono htop (le_iSup (fun m => ENNReal.ofReal (dyadicMax m f)) n)
          rw [ENNReal.toReal_ofReal'] at h1
          exact (le_max_left _ _).trans h1
        · push Not at hpos; rw [ENNReal.ofReal_eq_zero.mpr hpos]; exact bot_le
    dsimp only [M]; rw [heq, ENNReal.toReal_ofReal h0]
  -- For every t > 0, ν {f | k*h < t^(1/d) * supOnUnit f} = ν {f | k*h < t^(1/d) * M f}
  have htail_eq : ∀ t : ℝ,
      ν {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f} = ν {f | (k : ℝ) * h < t ^ (1 / d) * M f} := fun t => by
    refine measure_congr ?_
    filter_upwards [hM_ae] with f hf
    show ((k : ℝ) * h < t ^ (1 / d) * supOnUnit f) = ((k : ℝ) * h < t ^ (1 / d) * M f)
    rw [hf]
  -- Tonelli on (Set.Ioi 0, volume) × (Path, ν) for φ(t, f) = indicator {k*h < t^(1/d) * M f} (t^(-p-1))
  let φ : ℝ → Path → ℝ≥0∞ := fun t f =>
    Set.indicator {q : ℝ × Path | (k : ℝ) * h < q.1 ^ (1 / d) * M q.2}
      (fun q => ENNReal.ofReal (q.1 ^ (-p - 1))) (t, f)
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have hset : MeasurableSet {q : ℝ × Path | (k : ℝ) * h < q.1 ^ (1 / d) * M q.2} :=
      measurableSet_lt measurable_const ((measurable_fst.pow_const (1 / d)).mul (hM_meas.comp measurable_snd))
    exact ((measurable_fst.pow_const (-p - 1)).ennreal_ofReal).indicator hset
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := ν) hφ_meas.aemeasurable
  -- Compute LHS of hswap
  have hLHS : ∀ t : ℝ, 0 < t →
      (∫⁻ f, φ t f ∂ν) = ENNReal.ofReal (t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f}) := fun t ht => by
    have hset_t : MeasurableSet {f : Path | (k : ℝ) * h < t ^ (1 / d) * M f} :=
      measurableSet_lt measurable_const (measurable_const.mul hM_meas)
    have hfn : (fun f => φ t f) =
        Set.indicator {f : Path | (k : ℝ) * h < t ^ (1 / d) * M f} (fun _ => ENNReal.ofReal (t ^ (-p - 1))) := by
      funext f; simp [φ, Set.indicator_apply]
    rw [hfn, lintegral_indicator_const hset_t, ← htail_eq t, measureReal_def,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hLHS_int : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ f, φ t f ∂ν) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f}) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => hLHS t ht
  -- Compute RHS of hswap for each f : Path
  have hRHS_f : ∀ f : Path, (∫⁻ t in Set.Ioi (0 : ℝ), φ t f) =
      ENNReal.ofReal ((1 / p) * h ^ (-(d * p)) * (M f / (k : ℝ)) ^ (d * p)) := fun f => by
    by_cases hMf : M f = 0
    · have h0 : ∀ t ∈ Set.Ioi (0 : ℝ), φ t f = 0 := fun t _ => by
        simp only [φ, Set.indicator_apply, Set.mem_setOf_eq, hMf, mul_zero]
        rw [if_neg (not_lt.mpr hkh_pos.le)]
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero, hMf, zero_div,
        Real.zero_rpow (mul_pos hd hp).ne', mul_zero, ENNReal.ofReal_zero]
    · have hMf_pos : 0 < M f := lt_of_le_of_ne (hM_nn f) (Ne.symm hMf)
      set c₀ : ℝ := ((k : ℝ) * h / M f) ^ d
      have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hkh_pos hMf_pos) d
      have hiff : ∀ t ∈ Set.Ioi (0 : ℝ), ((k : ℝ) * h < t ^ (1 / d) * M f) ↔ c₀ < t := fun t ht => by
        have ht_pos : 0 < t := ht
        rw [← div_lt_iff₀ hMf_pos]
        constructor
        · intro hlt
          have h1 := Real.rpow_lt_rpow (div_pos hkh_pos hMf_pos).le hlt hd
          rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hd.ne', Real.rpow_one] at h1
          exact h1
        · intro hlt
          have h1 := Real.rpow_lt_rpow hc₀_pos.le hlt (one_div_pos.mpr hd)
          dsimp only [c₀] at h1
          rw [← Real.rpow_mul (div_pos hkh_pos hMf_pos).le, mul_one_div_cancel hd.ne', Real.rpow_one] at h1
          exact h1
      have hfn : Set.EqOn (fun t => φ t f)
          (Set.indicator (Set.Ioi c₀) (fun t => ENNReal.ofReal (t ^ (-p - 1)))) (Set.Ioi (0 : ℝ)) := fun t ht => by
        simp only [φ, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ioi]
        by_cases hc : c₀ < t
        · rw [if_pos ((hiff t ht).mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc ((hiff t ht).mp h)), if_neg hc]
      rw [setLIntegral_congr_fun measurableSet_Ioi hfn, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hc₀_pos.le)]
      have hint_rpow := integrableOn_Ioi_rpow_of_lt (a := -p - 1) (c := c₀) (by linarith) hc₀_pos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.rpow_nonneg (lt_trans hc₀_pos ht).le _)]
      rw [integral_Ioi_rpow_of_lt (a := -p - 1) (c := c₀) (by linarith) hc₀_pos]
      congr 1
      have hpow_c0 : c₀ ^ (-p - 1 + 1) = h ^ (-(d * p)) * (M f / (k : ℝ)) ^ (d * p) := by
        dsimp only [c₀]
        rw [show -p - 1 + 1 = -p by ring, ← Real.rpow_mul (div_pos hkh_pos hMf_pos).le,
          show d * -p = -(d * p) by ring,
          show (k : ℝ) * h / M f = h * ((k : ℝ) / M f) by ring,
          Real.mul_rpow hh.le (div_pos hk_pos hMf_pos).le,
          Real.rpow_neg (div_pos hk_pos hMf_pos).le, ← Real.inv_rpow (div_pos hk_pos hMf_pos).le,
          inv_div]
      rw [hpow_c0, show -p - 1 + 1 = -p by ring]
      field_simp [hp.ne']
  -- Combine LHS = RHS!
  have hMpow_int : Integrable (fun f => (M f / (k : ℝ)) ^ (d * p)) ν := by
    refine hint.congr ?_
    filter_upwards [hM_ae] with f hf
    unfold Mpower; rw [hf]
  have hRHS_val : (∫⁻ f, (∫⁻ t in Set.Ioi (0 : ℝ), φ t f) ∂ν) =
      ENNReal.ofReal ((1 / p) * h ^ (-(d * p)) * criticalMoment ν k (d * p)) := by
    simp_rw [hRHS_f]
    rw [← ofReal_integral_eq_lintegral_ofReal (hMpow_int.const_mul _)
      (ae_of_all _ fun f => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _))
        (Real.rpow_nonneg (div_nonneg (hM_nn f) hk_pos.le) _)),
      integral_const_mul]
    congr 2
    unfold criticalMoment
    refine integral_congr_ae ?_
    filter_upwards [hM_ae] with f hf; unfold Mpower; rw [hf]
  have hlin_eq : (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f})) =
      ENNReal.ofReal ((1 / p) * h ^ (-(d * p)) * criticalMoment ν k (d * p)) := by
    rw [← hLHS_int, hswap, hRHS_val]
  -- Integrability on Set.Ioi 0
  have hmeas_g : Measurable (fun t : ℝ => t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f}) := by
    have htail_m : Measurable (fun t : ℝ => ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f}) := by
      have h2 : Measurable (fun t : ℝ => (ν {f | (k : ℝ) * h < t ^ (1 / d) * M f}).toReal) := by
        let ψ : ℝ → Path → ℝ≥0∞ := fun t f =>
          Set.indicator {q : ℝ × Path | (k : ℝ) * h < q.1 ^ (1 / d) * M q.2} (fun _ => 1) (t, f)
        have hψ_m : Measurable (Function.uncurry ψ) :=
          measurable_const.indicator
            (measurableSet_lt measurable_const ((measurable_fst.pow_const (1 / d)).mul (hM_meas.comp measurable_snd)))
        have heq : ∀ t : ℝ, ∫⁻ f, ψ t f ∂ν = ν {f | (k : ℝ) * h < t ^ (1 / d) * M f} := fun t => by
          have hst : MeasurableSet {f : Path | (k : ℝ) * h < t ^ (1 / d) * M f} :=
            measurableSet_lt measurable_const (measurable_const.mul hM_meas)
          have hfn : (fun f => ψ t f) = Set.indicator {f : Path | (k : ℝ) * h < t ^ (1 / d) * M f} (fun _ => 1) := by
            funext f; simp [ψ, Set.indicator_apply]
          rw [hfn, lintegral_indicator_const hst, one_mul]
        have hm := (hψ_m.lintegral_prod_right' (ν := ν)).ennreal_toReal
        have heq_m : (fun t : ℝ => (∫⁻ f, Function.uncurry ψ (t, f) ∂ν).toReal) =
            fun t : ℝ => (ν {f | (k : ℝ) * h < t ^ (1 / d) * M f}).toReal :=
          funext fun t => by dsimp only [Function.uncurry]; rw [heq t]
        rwa [← heq_m]
      have heq_f : (fun t : ℝ => ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f}) =
          (fun t : ℝ => (ν {f | (k : ℝ) * h < t ^ (1 / d) * M f}).toReal) :=
        funext fun t => by rw [measureReal_def, htail_eq t]
      rw [heq_f]; exact h2
    exact (measurable_id.pow_const (-p - 1)).mul htail_m
  have hint_Ioi : IntegrableOn (fun t : ℝ => t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f})
      (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) measureReal_nonneg), hlin_eq]
    exact ENNReal.ofReal_lt_top
  have hK0_eq : K_int ν α k p h 0 = (1 / p) * h ^ (-(d * p)) * criticalMoment ν k (d * p) := by
    unfold K_int
    have hnn_rhs : 0 ≤ (1 / p) * h ^ (-(d * p)) * criticalMoment ν k (d * p) := by
      have hcm_nn : 0 ≤ criticalMoment ν k (d * p) := by
        unfold criticalMoment
        refine integral_nonneg_of_ae ?_
        filter_upwards [supOnUnit_nonneg_ae hC] with f hf
        unfold Mpower; exact Real.rpow_nonneg (div_nonneg hf hk_pos.le) _
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _)) hcm_nn
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) measureReal_nonneg)
    rw [hlin_eq] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) measureReal_nonneg)),
      ENNReal.toReal_ofReal hnn_rhs] at h2
    exact h2
  -- Convergence K_r(h) → K_0(h) as r ↓ 0 via DCT on Set.Ioi 0
  have hKr_lim : Tendsto (fun r : ℝ => K_int ν α k p h r) (𝓝[>] 0) (𝓝 (K_int ν α k p h 0)) := by
    let g : ℝ → ℝ := fun t => t ^ (-p - 1) * ν.real {f | (k : ℝ) * h < t ^ (1 / d) * supOnUnit f}
    have hrew : ∀ r : ℝ, 0 < r → K_int ν α k p h r =
        ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi r) g t := fun r hr => by
      unfold K_int
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hr.le)]
    have hdct : Tendsto (fun r : ℝ => ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi r) g t)
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
      refine tendsto_integral_filter_of_dominated_convergence g
        (Eventually.of_forall fun r => (hmeas_g.indicator measurableSet_Ioi).aestronglyMeasurable)
        (Eventually.of_forall fun r => ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have hgt : 0 ≤ g t := mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) measureReal_nonneg
          by_cases hmem : t ∈ Set.Ioi r
          · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hgt]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hgt)
        hint_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have ht_pos : 0 < t := ht
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT ht_pos] with r hr
          exact (Set.indicator_of_mem hr.2 g).symm)
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hrew r hr).symm
  exact ⟨hint_Ioi, hK0_eq, hKr_lim⟩

end KIntegral

section ScaleRatios

/-- `critTime(x) / x → ∞` for every `α > 1` under integer load `k`. -/
lemma critTime_div_x_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => critTime μ A B α k x / x) atTop atTop := by
  by_cases hα2 : α < 2
  · have hH0 := regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF
    have hinv : Tendsto (fun x => (H (tail μ (B 0)) x)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hH0
        (by filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
            exact mul_pos hx hFx))
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
    unfold critTime T H; simp [hα2]; field_simp [hx.ne', hFx.ne']
  · have hV0 := V_div_x_tendsto_zero hk hα hQ hF hlight
    have hVpos := V_pos_eventually hk hα hQ hF hlight
    have hinv : Tendsto (fun x => (V μ (A 0) (B 0) (k : ℝ) x / x)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hV0
        (by filter_upwards [eventually_gt_atTop (0 : ℝ), hVpos] with x hx hVx
            exact div_pos hVx hx))
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hVpos] with x hx hVx
    unfold critTime T; simp [hα2]; field_simp [hx.ne', hVx.ne']

/-- `critTime(x) → ∞` as `x → ∞`. -/
lemma critTime_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => critTime μ A B α k x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (critTime_div_x_tendsto_atTop hk hα hQ hF hlight)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (critTime_div_x_tendsto_atTop hk hα hQ hF hlight).eventually (eventually_ge_atTop (0 : ℝ))] with x hx hdiv_nn
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
  exact (div_le_iff₀ hx_pos).mpr (le_mul_of_one_le_right (mul_nonneg hdiv_nn hx_pos.le) hx |>.trans_eq' (by rw [div_mul_cancel₀ _ hx_pos.ne'])) |>.trans_eq (by rw [div_mul_cancel₀ _ hx_pos.ne'])

/-- `critTime(x) * F(x) ≤ 1` eventually for all `α > 1` (equals `1` for `α < 2`, tends to `0` for `α ≥ 2`). -/
lemma critTime_mul_F_eventually_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, critTime μ A B α k x * tail μ (B 0) x ≤ 1 := by
  have _ := hα
  by_cases hα2 : α < 2
  · filter_upwards [regularServiceTail_pos hF] with x hFx
    unfold critTime T; simp only [hα2, ↓reduceIte]
    rw [one_div_mul_cancel hFx.ne']
  · have ho := V_x_sq_F_littleO hk (not_lt.mp hα2) hQ hF hlight
    filter_upwards [ho.eventually (gt_mem_nhds one_pos)] with x hx
    unfold critTime T; simp only [hα2, ↓reduceIte]
    rw [div_mul_eq_mul_div]; exact hx.le

/-- `H(T(x))` Potter/ratio comparison: for `α < 2`, `B_0 / B_1 = H(x)^(m+1) / H(T)^m → 0` when `p = m(α - 1) < 1`. -/
lemma B0_div_B1_tendsto_zero_of_p_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α)
    (hp_lt : (m : ℝ) * (α - 1) < 1)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => H (tail μ (B 0)) x ^ (m + 1) / H (tail μ (B 0)) (critTime μ A B α k x) ^ m)
      atTop (𝓝 0) := by
  have hα2 : α < 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  set β : ℝ := α - 1
  set p : ℝ := (m : ℝ) * β
  have hβ : 0 < β := by dsimp only [β]; linarith
  have h1mp : 0 < 1 - p := by dsimp only [p]; linarith
  set ζ : ℝ := (1 - p) / (2 * (m : ℝ))
  have hζ : 0 < ζ := by positivity
  obtain ⟨y₀, hy₀_pos, C₁, hC₁_pos, _, _, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ
  have hTx := critTime_div_x_tendsto_atTop hk hα hQ hF hlight
  have hdom : Tendsto (fun x => (C₁ ^ (-(m : ℤ))) * (critTime μ A B α k x / x) ^ (-(1 - p) / 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (-(1 - p) / 2)) atTop (𝓝 0) := by
      rw [show -(1 - p) / 2 = -((1 - p) / 2) by ring]
      exact tendsto_rpow_neg_atTop (by positivity)
    simpa [mul_zero] using (h1.comp hTx).const_mul (C₁ ^ (-(m : ℤ)))
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      (critTime_tendsto_atTop hk hα hQ hF hlight).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hTx_pos
    exact div_nonneg (pow_nonneg (mul_nonneg hx.le (tail_nonneg μ (B 0) _)) _)
      (pow_nonneg (mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)) _)
  · filter_upwards [eventually_ge_atTop (max y₀ 1), regularServiceTail_pos hF,
      hTx.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hFx hTx_ge1
    have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hx)
    set Tx := critTime μ A B α k x
    have hTx_eq : Tx = 1 / tail μ (B 0) x := by change critTime μ A B α k x = _; unfold critTime T; simp [hα2]
    have hTx_pos : 0 < Tx := by rw [hTx_eq]; exact one_div_pos.mpr hFx
    have hTx_div : Tx / x = (H (tail μ (B 0)) x)⁻¹ := by
      rw [hTx_eq]; unfold H; field_simp [hx_pos.ne', hFx.ne']
    have hpot_x := (hpot x hx_y0 (Tx / x) hTx_ge1).1
    rw [div_mul_cancel₀ _ hx_pos.ne', le_div_iff₀ hFx] at hpot_x
    have hHT_lb : C₁ * (Tx / x) ^ (-β - ζ) * H (tail μ (B 0)) x ≤ H (tail μ (B 0)) Tx := by
      unfold H
      have h1 : (Tx / x) * (Tx / x) ^ (-α - ζ) = (Tx / x) ^ (-β - ζ) := by
        rw [← Real.rpow_one_add' (div_nonneg hTx_pos.le hx_pos.le) (by linarith [hβ, hζ])]
        congr 1; ring
      calc C₁ * (Tx / x) ^ (-β - ζ) * (x * tail μ (B 0) x)
          = Tx * (C₁ * (Tx / x) ^ (-α - ζ) * tail μ (B 0) x) := by rw [← h1]; field_simp [hx_pos.ne']
        _ ≤ Tx * tail μ (B 0) Tx := mul_le_mul_of_nonneg_left hpot_x hTx_pos.le
    have hHx_pos : 0 < H (tail μ (B 0)) x := mul_pos hx_pos hFx
    have hpow_lb : C₁ ^ m * (Tx / x) ^ (-p - (m : ℝ) * ζ) * H (tail μ (B 0)) x ^ m ≤
        H (tail μ (B 0)) Tx ^ m := by
      have h1 := pow_le_pow_left₀ (by positivity) hHT_lb m
      conv_lhs at h1 =>
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Tx / x) ^ (-β - ζ)) m,
          ← Real.rpow_mul (div_nonneg hTx_pos.le hx_pos.le),
          show (-β - ζ) * (m : ℝ) = -p - (m : ℝ) * ζ by dsimp only [p]; ring]
      exact h1
    have hrat_eq : H (tail μ (B 0)) x ^ (m + 1) / (C₁ ^ m * (Tx / x) ^ (-p - (m : ℝ) * ζ) * H (tail μ (B 0)) x ^ m) =
        C₁ ^ (-(m : ℤ)) * (Tx / x) ^ (-(1 - p) / 2) := by
      have hHx_inv : H (tail μ (B 0)) x = (Tx / x) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, hTx_div, inv_inv]
      have h1 : (Tx / x) ^ (-(1 : ℝ)) / (Tx / x) ^ (-p - (m : ℝ) * ζ) = (Tx / x) ^ (-(1 - p) / 2) := by
        rw [← Real.rpow_sub (by positivity)]
        congr 1
        have hmζ : (m : ℝ) * ζ = (1 - p) / 2 := by
          dsimp only [ζ]; field_simp [(by exact_mod_cast hm : (0 : ℝ) < (m : ℝ)).ne']
        linarith
      rw [pow_succ', mul_div_mul_right _ _ (pow_pos hHx_pos m).ne', hHx_inv,
        div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm ((Tx / x) ^ (-(1 : ℝ))) (C₁ ^ m)⁻¹,
        mul_assoc, ← div_eq_mul_inv, h1, zpow_neg, zpow_natCast]
    calc H (tail μ (B 0)) x ^ (m + 1) / H (tail μ (B 0)) Tx ^ m
        ≤ H (tail μ (B 0)) x ^ (m + 1) / (C₁ ^ m * (Tx / x) ^ (-p - (m : ℝ) * ζ) * H (tail μ (B 0)) x ^ m) :=
          div_le_div_of_nonneg_left (pow_nonneg hHx_pos.le _) (by positivity) hpow_lb
      _ = C₁ ^ (-(m : ℤ)) * (Tx / x) ^ (-(1 - p) / 2) := hrat_eq

/-- For `α ≥ 2`, `V(x)` is slowly varying and nondecreasing, hence `V(x) = O(x^δ)` for every `δ > 0`. -/
lemma V_le_rpow_eventually {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α δ : ℝ}
    (hk : 0 < k) (hα : 2 ≤ α) (hδ : 0 < δ)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, V μ (A 0) (B 0) (k : ℝ) x ≤ C * x ^ δ := by
  have hV_sv := (V_slowly_varying hk hα hQ hF hlight).2 2 (by norm_num : (0 : ℝ) < 2)
  have hV_pos := V_pos_eventually hk (by linarith) hQ hF hlight
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hev := (hV_sv.eventually (gt_mem_nhds h2δ)).and (hV_pos.and (eventually_ge_atTop (1 : ℝ)))
  rcases eventually_atTop.mp hev with ⟨x₀, hx₀⟩
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (hx₀ x₀ le_rfl).2.2
  have hV_step : ∀ u ≥ x₀, V μ (A 0) (B 0) (k : ℝ) (2 * u) ≤ (2 : ℝ) ^ δ * V μ (A 0) (B 0) (k : ℝ) u := fun u hu => by
    have h := hx₀ u hu
    exact ((div_lt_iff₀ h.2.1).mp h.1).le
  have hV_mono : ∀ x y : ℝ, x ≤ y → V μ (A 0) (B 0) (k : ℝ) x ≤ V μ (A 0) (B 0) (k : ℝ) y := fun x y hxy => by
    unfold V
    have hmeas : Measurable (fun ω => B 0 ω - (k : ℝ) * A 0 ω) :=
      (hQ.measurableB 0).sub (measurable_const.mul (hQ.measurableA 0))
    have hint : ∀ z : ℝ, Integrable (Set.indicator {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ z}
        (fun ω => (B 0 ω - (k : ℝ) * A 0 ω) ^ (2 : ℕ))) μ := fun z =>
      Integrable.of_bound
        ((hmeas.pow_const 2).indicator (measurableSet_le (continuous_abs.measurable.comp hmeas) measurable_const)).aestronglyMeasurable
        (max z 0 ^ (2 : ℕ))
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          by_cases h : |B 0 ω - (k : ℝ) * A 0 ω| ≤ z
          · rw [Set.indicator_of_mem (show ω ∈ _ from h), abs_of_nonneg (sq_nonneg _),
              ← sq_abs (B 0 ω - (k : ℝ) * A 0 ω)]
            exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (le_max_left z 0)) 2
          · rw [Set.indicator_of_notMem (show ω ∉ _ from h), abs_zero]; positivity)
    refine integral_mono (hint x) (hint y) fun ω => ?_
    by_cases hx : |B 0 ω - (k : ℝ) * A 0 ω| ≤ x
    · rw [Set.indicator_of_mem (show ω ∈ _ from hx),
        Set.indicator_of_mem (show ω ∈ _ from hx.trans hxy)]
    · rw [Set.indicator_of_notMem (show ω ∉ _ from hx)]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
  have hV_pow2 : ∀ n : ℕ, V μ (A 0) (B 0) (k : ℝ) ((2 : ℝ) ^ n * x₀) ≤
      ((2 : ℝ) ^ δ) ^ n * V μ (A 0) (B 0) (k : ℝ) x₀ := fun n => by
    induction n with
    | zero => simp
    | succ r ihr =>
      have hge : x₀ ≤ (2 : ℝ) ^ r * x₀ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        nlinarith
      calc V μ (A 0) (B 0) (k : ℝ) ((2 : ℝ) ^ (r + 1) * x₀)
          = V μ (A 0) (B 0) (k : ℝ) (2 * ((2 : ℝ) ^ r * x₀)) := by congr 1; ring
        _ ≤ (2 : ℝ) ^ δ * V μ (A 0) (B 0) (k : ℝ) ((2 : ℝ) ^ r * x₀) := hV_step _ hge
        _ ≤ (2 : ℝ) ^ δ * (((2 : ℝ) ^ δ) ^ r * V μ (A 0) (B 0) (k : ℝ) x₀) :=
            mul_le_mul_of_nonneg_left ihr (Real.rpow_nonneg (by norm_num) _)
        _ = ((2 : ℝ) ^ δ) ^ (r + 1) * V μ (A 0) (B 0) (k : ℝ) x₀ := by rw [pow_succ']; ring
  set C : ℝ := (2 : ℝ) ^ δ * x₀ ^ (-δ) * V μ (A 0) (B 0) (k : ℝ) x₀
  have hVx₀ : 0 < V μ (A 0) (B 0) (k : ℝ) x₀ := (hx₀ x₀ le_rfl).2.1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
  set n : ℕ := Nat.log 2 ⌊x / x₀⌋₊
  have hrat_ge1 : 1 ≤ x / x₀ := (one_le_div hx₀_pos).mpr hx
  have hfl_pos : 1 ≤ ⌊x / x₀⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hrat_ge1 |>.ne')
  have h2n_le : (2 : ℝ) ^ n ≤ x / x₀ := by
    have h1 : 2 ^ n ≤ ⌊x / x₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ n ≤ (⌊x / x₀⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hx_le_2n1 : x ≤ (2 : ℝ) ^ (n + 1) * x₀ := by
    have h1 : ⌊x / x₀⌋₊ < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h2 : x / x₀ < ((2 ^ (n + 1) : ℕ) : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h1)
    have h3 : ((2 ^ (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) := by push_cast; rfl
    rw [h3, div_lt_iff₀ hx₀_pos] at h2
    exact h2.le
  have hpow_le : ((2 : ℝ) ^ δ) ^ n ≤ (x / x₀) ^ δ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) n, ← Real.rpow_mul (by norm_num), mul_comm δ (n : ℝ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) h2n_le hδ.le
  calc V μ (A 0) (B 0) (k : ℝ) x
      ≤ V μ (A 0) (B 0) (k : ℝ) ((2 : ℝ) ^ (n + 1) * x₀) := hV_mono _ _ hx_le_2n1
    _ ≤ ((2 : ℝ) ^ δ) ^ (n + 1) * V μ (A 0) (B 0) (k : ℝ) x₀ := hV_pow2 (n + 1)
    _ = (2 : ℝ) ^ δ * ((2 : ℝ) ^ δ) ^ n * V μ (A 0) (B 0) (k : ℝ) x₀ := by rw [pow_succ']
    _ ≤ (2 : ℝ) ^ δ * (x / x₀) ^ δ * V μ (A 0) (B 0) (k : ℝ) x₀ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hVx₀.le
    _ = C * x ^ δ := by
        dsimp only [C]
        rw [Real.div_rpow hx_pos.le hx₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx₀_pos.le]
        ring

/-- For `p = m * (α - 1) > 1` and `m ≥ 2`, `B_1 / B_0 = H(T)^m / H(x)^(m + 1) → 0`. -/
lemma B1_div_B0_tendsto_zero_of_p_gt_one_m_gt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α : ℝ}
    (hk : 0 < k) (hm2 : 2 ≤ m) (hα : 1 < α)
    (hp_gt : 1 < (m : ℝ) * (α - 1))
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => H (tail μ (B 0)) (critTime μ A B α k x) ^ m / H (tail μ (B 0)) x ^ (m + 1))
      atTop (𝓝 0) := by
  set β : ℝ := α - 1
  set p : ℝ := (m : ℝ) * β
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hTx := critTime_div_x_tendsto_atTop hk hα hQ hF hlight
  by_cases hα2 : α < 2
  · -- Case α < 2: T / x = H(x)⁻¹, exponent is 1 - p + m * ζ = -(p - 1)/2 < 0
    set ζ : ℝ := (p - 1) / (2 * (m : ℝ))
    have hζ : 0 < ζ := div_pos (by dsimp only [p]; linarith) (by positivity)
    obtain ⟨y₀, hy₀_pos, _, _, C₂, hC₂_pos, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ
    have hdom : Tendsto (fun x => C₂ ^ m * (critTime μ A B α k x / x) ^ (-((p - 1) / 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by dsimp only [p]; linarith : 0 < (p - 1) / 2)).comp hTx).const_mul (C₂ ^ m)
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        (critTime_tendsto_atTop hk hα hQ hF hlight).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hTx_pos
      exact div_nonneg (pow_nonneg (mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)) _)
        (pow_nonneg (mul_nonneg hx.le (tail_nonneg μ (B 0) _)) _)
    · filter_upwards [eventually_ge_atTop (max y₀ 1), regularServiceTail_pos hF,
        hTx.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hFx hTx_ge1
      have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hx)
      set Tx := critTime μ A B α k x
      have hTx_eq : Tx = 1 / tail μ (B 0) x := by change critTime μ A B α k x = _; unfold critTime T; simp [hα2]
      have hTx_pos : 0 < Tx := by rw [hTx_eq]; exact one_div_pos.mpr hFx
      have hTx_div : Tx / x = (H (tail μ (B 0)) x)⁻¹ := by
        rw [hTx_eq]; unfold H; field_simp [hx_pos.ne', hFx.ne']
      have hpot_x := (hpot x hx_y0 (Tx / x) hTx_ge1).2
      rw [div_mul_cancel₀ _ hx_pos.ne', div_le_iff₀ hFx] at hpot_x
      have hHT_ub : H (tail μ (B 0)) Tx ≤ C₂ * (Tx / x) ^ (-β + ζ) * H (tail μ (B 0)) x := by
        unfold H
        have hζ_lt_β : ζ < β := by
          change (p - 1) / (2 * (m : ℝ)) < β
          rw [div_lt_iff₀ (by positivity)]
          have hp_eq : p = (m : ℝ) * β := rfl
          nlinarith [hβ, hm_pos]
        have h1 : (Tx / x) * (Tx / x) ^ (-α + ζ) = (Tx / x) ^ (-β + ζ) := by
          rw [← Real.rpow_one_add' (div_nonneg hTx_pos.le hx_pos.le) (by
            have hβ_eq : β = α - 1 := rfl; linarith)]
          congr 1; ring
        calc Tx * tail μ (B 0) Tx
            ≤ Tx * (C₂ * (Tx / x) ^ (-α + ζ) * tail μ (B 0) x) := mul_le_mul_of_nonneg_left hpot_x hTx_pos.le
          _ = C₂ * ((Tx / x) * (Tx / x) ^ (-α + ζ)) * (x * tail μ (B 0) x) := by field_simp [hx_pos.ne']
          _ = C₂ * (Tx / x) ^ (-β + ζ) * (x * tail μ (B 0) x) := by rw [h1]
      have hHx_pos : 0 < H (tail μ (B 0)) x := mul_pos hx_pos hFx
      have hpow_ub : H (tail μ (B 0)) Tx ^ m ≤ C₂ ^ m * (Tx / x) ^ (-p + (m : ℝ) * ζ) * H (tail μ (B 0)) x ^ m := by
        have h1 := pow_le_pow_left₀ (mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)) hHT_ub m
        conv_rhs at h1 =>
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Tx / x) ^ (-β + ζ)) m,
            ← Real.rpow_mul (div_nonneg hTx_pos.le hx_pos.le),
            show (-β + ζ) * (m : ℝ) = -p + (m : ℝ) * ζ by dsimp only [p]; ring]
        exact h1
      calc H (tail μ (B 0)) Tx ^ m / H (tail μ (B 0)) x ^ (m + 1)
          ≤ (C₂ ^ m * (Tx / x) ^ (-p + (m : ℝ) * ζ) * H (tail μ (B 0)) x ^ m) /
              (H (tail μ (B 0)) x * H (tail μ (B 0)) x ^ m) := by
            rw [← pow_succ']; exact div_le_div_of_nonneg_right hpow_ub (pow_pos hHx_pos _).le
        _ = C₂ ^ m * ((Tx / x) ^ (-p + (m : ℝ) * ζ) * (Tx / x)) := by
            rw [mul_div_mul_right _ _ (pow_pos hHx_pos m).ne', div_eq_mul_inv, ← hTx_div]; ring
        _ = C₂ ^ m * (Tx / x) ^ (-((p - 1) / 2)) := by
            congr 1
            rw [← Real.rpow_add_one (div_pos hTx_pos hx_pos).ne']
            congr 1
            have hmζ : (m : ℝ) * ζ = (p - 1) / 2 := by
              change (m : ℝ) * ((p - 1) / (2 * (m : ℝ))) = (p - 1) / 2
              field_simp [hm_pos.ne']
            linarith
  · -- Case α ≥ 2, m ≥ 2: T / x ≥ c * x^(1 - δ), 1 / H(x) ≤ C * x^(β + δ), exponent ≤ -(m - 1) β / 2 < 0!
    have hα_ge2 : 2 ≤ α := not_lt.mp hα2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hgap : 0 < ((m : ℝ) - 1) * β := mul_pos hm1_pos hβ
    set δ : ℝ := min (1 / 2) (((m : ℝ) - 1) * β / (4 * (1 + p)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    set ζ : ℝ := min (β / 2) (((m : ℝ) - 1) * β / (4 * (m : ℝ)))
    have hζ_pos : 0 < ζ := lt_min (by positivity) (by positivity)
    obtain ⟨C_V, hC_V_pos, hev_V⟩ := V_le_rpow_eventually hk hα_ge2 hδ_pos hQ hF hlight
    obtain ⟨y₀, hy₀_pos, C₁, hC₁_pos, C₂, hC₂_pos, hpot_ζ⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ_pos
    obtain ⟨y₁, hy₁_pos, C₁', hC₁'_pos, _, _, hpot_δ⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hδ_pos
    obtain ⟨x_ref, hx_ref_ge, hFx_ref⟩ := (eventually_ge_atTop (max y₁ 1) |>.and (regularServiceTail_pos hF)).exists
    have hx_ref_pos : 0 < x_ref := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hx_ref_ge)
    have hH_ref_pos : 0 < H (tail μ (B 0)) x_ref := mul_pos hx_ref_pos hFx_ref
    set C_tot : ℝ := C₂ ^ m * C_V ^ (p - (m : ℝ) * ζ) * (C₁' * H (tail μ (B 0)) x_ref * x_ref ^ (β + δ))⁻¹
    have hdom : Tendsto (fun x : ℝ => C_tot * x ^ (-(((m : ℝ) - 1) * β / 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0 < ((m : ℝ) - 1) * β / 2)).const_mul C_tot
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        (critTime_tendsto_atTop hk hα hQ hF hlight).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hTx_pos
      exact div_nonneg (pow_nonneg (mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)) _)
        (pow_nonneg (mul_nonneg hx.le (tail_nonneg μ (B 0) _)) _)
    · filter_upwards [eventually_ge_atTop (max (max y₀ x_ref) 1), regularServiceTail_pos hF,
        hev_V, V_pos_eventually hk hα hQ hF hlight, hTx.eventually (eventually_ge_atTop (1 : ℝ))]
        with x hx hFx hVx_le hVx_pos hTx_ge1
      have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
      have hx_xref : x_ref ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
      have hx_ge1 : 1 ≤ x := le_trans (le_max_right _ _) hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
      set Tx := critTime μ A B α k x
      have hTx_eq : Tx = x ^ (2 : ℕ) / V μ (A 0) (B 0) (k : ℝ) x := by
        change critTime μ A B α k x = _; unfold critTime T; simp [hα2]
      have hTx_pos : 0 < Tx := by rw [hTx_eq]; exact div_pos (pow_pos hx_pos 2) hVx_pos
      have hTx_div_lb : C_V⁻¹ * x ^ (1 - δ) ≤ Tx / x := by
        rw [hTx_eq, show x ^ (2 : ℕ) / V μ (A 0) (B 0) (k : ℝ) x / x = x / V μ (A 0) (B 0) (k : ℝ) x by
          field_simp [hx_pos.ne', hVx_pos.ne']]
        calc C_V⁻¹ * x ^ (1 - δ) = x / (C_V * x ^ δ) := by
              rw [Real.rpow_sub hx_pos, Real.rpow_one]; field_simp [hC_V_pos.ne', (Real.rpow_pos_of_pos hx_pos δ).ne']
          _ ≤ x / V μ (A 0) (B 0) (k : ℝ) x := div_le_div_of_nonneg_left hx_pos.le hVx_pos hVx_le
      -- Upper bound H(T)^m / H(x)^m ≤ C₂^m * (T/x)^(-p + m ζ)
      have hpot_x := (hpot_ζ x hx_y0 (Tx / x) hTx_ge1).2
      rw [div_mul_cancel₀ _ hx_pos.ne', div_le_iff₀ hFx] at hpot_x
      have hHT_ub : H (tail μ (B 0)) Tx ≤ C₂ * (Tx / x) ^ (-β + ζ) * H (tail μ (B 0)) x := by
        unfold H
        have hζ_lt_β : ζ < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have h1 : (Tx / x) * (Tx / x) ^ (-α + ζ) = (Tx / x) ^ (-β + ζ) := by
          rw [← Real.rpow_one_add' (div_nonneg hTx_pos.le hx_pos.le) (by
            have hβ_eq : β = α - 1 := rfl; linarith)]
          congr 1; ring
        calc Tx * tail μ (B 0) Tx
            ≤ Tx * (C₂ * (Tx / x) ^ (-α + ζ) * tail μ (B 0) x) := mul_le_mul_of_nonneg_left hpot_x hTx_pos.le
          _ = C₂ * ((Tx / x) * (Tx / x) ^ (-α + ζ)) * (x * tail μ (B 0) x) := by field_simp [hx_pos.ne']
          _ = C₂ * (Tx / x) ^ (-β + ζ) * (x * tail μ (B 0) x) := by rw [h1]
      have hHx_pos : 0 < H (tail μ (B 0)) x := mul_pos hx_pos hFx
      have hpow_ub : H (tail μ (B 0)) Tx ^ m / H (tail μ (B 0)) x ^ m ≤ C₂ ^ m * (Tx / x) ^ (-(p - (m : ℝ) * ζ)) := by
        have h1 := pow_le_pow_left₀ (mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)) hHT_ub m
        conv_rhs at h1 =>
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Tx / x) ^ (-β + ζ)) m,
            ← Real.rpow_mul (div_nonneg hTx_pos.le hx_pos.le),
            show (-β + ζ) * (m : ℝ) = -(p - (m : ℝ) * ζ) by dsimp only [p]; ring]
        exact (div_le_iff₀ (pow_pos hHx_pos m)).mpr h1
      -- Lower bound H(x) ≥ C₁' * H(x_ref) * x_ref^(β + δ) * x^(-β - δ)
      have hHx_lb : C₁' * H (tail μ (B 0)) x_ref * x_ref ^ (β + δ) * x ^ (-β - δ) ≤ H (tail μ (B 0)) x := by
        have h1 := (hpot_δ x_ref (le_trans (le_max_left _ _) hx_ref_ge) (x / x_ref) ((one_le_div hx_ref_pos).mpr hx_xref)).1
        rw [div_mul_cancel₀ _ hx_ref_pos.ne', le_div_iff₀ hFx_ref] at h1
        unfold H
        have h2 : (x / x_ref) * (x / x_ref) ^ (-α - δ) = x_ref ^ (β + δ) * x ^ (-β - δ) := by
          rw [← Real.rpow_one_add' (div_nonneg hx_pos.le hx_ref_pos.le) (by linarith [hβ, hδ_pos]),
            show 1 + (-α - δ) = -(β + δ) by change 1 + (-α - δ) = -((α - 1) + δ); ring,
            Real.div_rpow hx_pos.le hx_ref_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hx_ref_pos.le, neg_neg, mul_comm, show -(β + δ) = -β - δ by ring]
        calc C₁' * (x_ref * tail μ (B 0) x_ref) * x_ref ^ (β + δ) * x ^ (-β - δ)
            = x * (C₁' * (x / x_ref) ^ (-α - δ) * tail μ (B 0) x_ref) := by
              have h3 : x_ref * (x_ref ^ (β + δ) * x ^ (-β - δ)) = x * (x / x_ref) ^ (-α - δ) := by
                rw [← h2]; field_simp [hx_ref_pos.ne']
              calc _ = C₁' * tail μ (B 0) x_ref * (x_ref * (x_ref ^ (β + δ) * x ^ (-β - δ))) := by ring
                _ = C₁' * tail μ (B 0) x_ref * (x * (x / x_ref) ^ (-α - δ)) := by rw [h3]
                _ = _ := by ring
          _ ≤ x * tail μ (B 0) x := mul_le_mul_of_nonneg_left h1 hx_pos.le
      have hpmζ_pos : 0 < p - (m : ℝ) * ζ := by
        have hζ_le : ζ ≤ β / 2 := min_le_left _ _
        dsimp only [p]; nlinarith
      have hTx_pow_ub : (Tx / x) ^ (-(p - (m : ℝ) * ζ)) ≤
          C_V ^ (p - (m : ℝ) * ζ) * x ^ (-(1 - δ) * (p - (m : ℝ) * ζ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < C_V⁻¹ * x ^ (1 - δ)) hTx_div_lb
          (neg_nonpos.mpr hpmζ_pos.le)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (inv_nonneg.mpr hC_V_pos.le) (Real.rpow_nonneg hx_pos.le _),
          Real.inv_rpow hC_V_pos.le, Real.rpow_neg hC_V_pos.le, inv_inv,
          ← Real.rpow_mul hx_pos.le]
        congr 2; ring
      have hexp_le : -(1 - δ) * (p - (m : ℝ) * ζ) + (β + δ) ≤ -(((m : ℝ) - 1) * β / 2) := by
        have hδ_le : δ ≤ ((m : ℝ) - 1) * β / (4 * (1 + p)) := min_le_right _ _
        have hζ_le : ζ ≤ ((m : ℝ) - 1) * β / (4 * (m : ℝ)) := min_le_right _ _
        have h1 : δ * (1 + p) ≤ ((m : ℝ) - 1) * β / 4 := by
          have := mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ 1 + p)
          have heq : ((m : ℝ) - 1) * β / (4 * (1 + p)) * (1 + p) = ((m : ℝ) - 1) * β / 4 := by
            field_simp [(by positivity : 0 < 1 + p).ne']
          linarith only [this, heq]
        have h2 : (m : ℝ) * ζ ≤ ((m : ℝ) - 1) * β / 4 := by
          have := mul_le_mul_of_nonneg_left hζ_le hm_pos.le
          have heq : (m : ℝ) * (((m : ℝ) - 1) * β / (4 * (m : ℝ))) = ((m : ℝ) - 1) * β / 4 := by
            field_simp [hm_pos.ne']
          linarith only [this, heq]
        have h3 : (1 - δ) * ((m : ℝ) * ζ) ≤ (m : ℝ) * ζ :=
          mul_le_of_le_one_left (mul_nonneg hm_pos.le hζ_pos.le) (by linarith only [hδ_pos])
        have h4 : -(1 - δ) * (p - (m : ℝ) * ζ) + (β + δ) =
            -(p - β) + δ * (1 + p) + (1 - δ) * ((m : ℝ) * ζ) := by ring
        have h5 : p - β = ((m : ℝ) - 1) * β := by dsimp only [p]; ring
        linarith only [h1, h2, h3, h4, h5]
      calc H (tail μ (B 0)) Tx ^ m / H (tail μ (B 0)) x ^ (m + 1)
          = (H (tail μ (B 0)) Tx ^ m / H (tail μ (B 0)) x ^ m) / H (tail μ (B 0)) x := by
            rw [pow_succ, div_div]
        _ ≤ (C₂ ^ m * (Tx / x) ^ (-(p - (m : ℝ) * ζ))) / (C₁' * H (tail μ (B 0)) x_ref * x_ref ^ (β + δ) * x ^ (-β - δ)) :=
            div_le_div₀ (by positivity) hpow_ub (by positivity) hHx_lb
        _ ≤ (C₂ ^ m * (C_V ^ (p - (m : ℝ) * ζ) * x ^ (-(1 - δ) * (p - (m : ℝ) * ζ)))) /
              (C₁' * H (tail μ (B 0)) x_ref * x_ref ^ (β + δ) * x ^ (-β - δ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTx_pow_ub (by positivity)) (by positivity)
        _ = C_tot * x ^ (-(1 - δ) * (p - (m : ℝ) * ζ) + (β + δ)) := by
            dsimp only [C_tot]
            have hsub : x ^ (-(1 - δ) * (p - (m : ℝ) * ζ)) / x ^ (-β - δ) =
                x ^ (-(1 - δ) * (p - (m : ℝ) * ζ) + (β + δ)) := by
              rw [← Real.rpow_sub hx_pos]; congr 1; ring
            rw [← hsub]; field_simp [(by positivity : 0 < C₁' * H (tail μ (B 0)) x_ref * x_ref ^ (β + δ)).ne',
              (Real.rpow_pos_of_pos hx_pos (-β - δ)).ne']
        _ ≤ C_tot * x ^ (-(((m : ℝ) - 1) * β / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le) (by positivity)

/-- Uniform ratio of `H(t * x)^m / H(x)^m → t^(-m * (α - 1))` on any compact `[a, b] ⊂ (0, ∞)`. -/
lemma regularServiceTail_H_pow_uniform_compact {α a b : ℝ} {m : ℕ} {F : ℝ → ℝ}
    (hα : 1 < α) (ha : 0 < a) (hab : a ≤ b)
    (hanti : Antitone F) (hF : RegularServiceTail α F) :
    ∀ ε > 0, ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      (1 - ε) * t ^ (-((m : ℝ) * (α - 1))) * H F x ^ m ≤ H F (t * x) ^ m ∧
      H F (t * x) ^ m ≤ (1 + ε) * t ^ (-((m : ℝ) * (α - 1))) * H F x ^ m := by
  intro ε hε
  -- For m = 0 both sides are 1; for m ≥ 1 pick small δ > 0 with (1 - δ)^m ≥ 1 - ε and (1 + δ)^m ≤ 1 + ε
  by_cases hm0 : m = 0
  · subst hm0
    filter_upwards with x t _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one, pow_zero]
    exact ⟨by linarith, by linarith⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hcont_lo : ContinuousAt (fun δ : ℝ => (1 - δ) ^ m) 0 := by fun_prop
    have hcont_hi : ContinuousAt (fun δ : ℝ => (1 + δ) ^ m) 0 := by fun_prop
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_lo (min ε (1 / 2)) (lt_min hε (by norm_num))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_hi (min ε (1 / 2)) (lt_min hε (by norm_num))
    set δ : ℝ := min (min δ₁ δ₂ / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ₁ δ₂])
    have hδ_lt2 : δ < δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ₁ δ₂])
    have h1mδ : 1 - ε ≤ (1 - δ) ^ m := by
      have h1 := hδ₁ (show dist δ 0 < δ₁ by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt1)
      simp only [sub_zero, one_pow, Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1, min_le_left ε (1 / 2)]
    have h1pδ : (1 + δ) ^ m ≤ 1 + ε := by
      have h1 := hδ₂ (show dist δ 0 < δ₂ by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt2)
      simp only [add_zero, one_pow, Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2, min_le_left ε (1 / 2)]
    -- Uniform compact convergence of F(t * x) / F(x) → t^(-α) with tolerance δ * b^(-α)
    set η : ℝ := δ * b ^ (-α)
    have hη_pos : 0 < η := mul_pos hδ_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hab) (-α))
    have hunif := regularServiceTail_uniform_compact (by linarith) hanti hF ha hab hη_pos
    filter_upwards [hunif, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx_unif hx_pos hFx
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hF_bd := hx_unif t ht
    have htb : b ^ (-α) ≤ t ^ (-α) := Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by linarith)
    have hη_le : η ≤ δ * t ^ (-α) := mul_le_mul_of_nonneg_left htb hδ_pos.le
    have hF_lo : (1 - δ) * t ^ (-α) * F x ≤ F (t * x) := by
      have h1 : t ^ (-α) - η ≤ F (t * x) / F x := by linarith [(abs_le.mp hF_bd).1]
      have h2 := (le_div_iff₀ hFx).mp h1
      nlinarith
    have hF_hi : F (t * x) ≤ (1 + δ) * t ^ (-α) * F x := by
      have h1 : F (t * x) / F x ≤ t ^ (-α) + η := by linarith [(abs_le.mp hF_bd).2]
      have h2 := (div_le_iff₀ hFx).mp h1
      nlinarith
    have hpow_t : t * t ^ (-α) = t ^ (-(α - 1)) := by
      rw [← Real.rpow_one_add' ht_pos.le (by linarith)]; congr 1; ring
    have hH_lo : (1 - δ) * t ^ (-(α - 1)) * H F x ≤ H F (t * x) := by
      unfold H
      calc (1 - δ) * t ^ (-(α - 1)) * (x * F x)
          = (t * x) * ((1 - δ) * t ^ (-α) * F x) := by rw [← hpow_t]; ring
        _ ≤ (t * x) * F (t * x) := mul_le_mul_of_nonneg_left hF_lo (mul_nonneg ht_pos.le hx_pos.le)
    have hH_hi : H F (t * x) ≤ (1 + δ) * t ^ (-(α - 1)) * H F x := by
      unfold H
      calc (t * x) * F (t * x)
          ≤ (t * x) * ((1 + δ) * t ^ (-α) * F x) := mul_le_mul_of_nonneg_left hF_hi (mul_nonneg ht_pos.le hx_pos.le)
        _ = (1 + δ) * t ^ (-(α - 1)) * (x * F x) := by rw [← hpow_t]; ring
    have hH_nn : 0 ≤ H F (t * x) :=
      le_trans (mul_nonneg (mul_nonneg (by linarith [min_le_right (min δ₁ δ₂ / 2) (1 / 2)])
        (Real.rpow_nonneg ht_pos.le _)) (mul_nonneg hx_pos.le hFx.le)) hH_lo
    have hHx_pos : 0 < H F x := mul_pos hx_pos hFx
    have hpow_m : (t ^ (-(α - 1))) ^ m = t ^ (-((m : ℝ) * (α - 1))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    constructor
    · have h1 := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by linarith [min_le_right (min δ₁ δ₂ / 2) (1 / 2)])
          (Real.rpow_nonneg ht_pos.le _)) hHx_pos.le) hH_lo m
      rw [mul_pow, mul_pow, hpow_m] at h1
      calc (1 - ε) * t ^ (-((m : ℝ) * (α - 1))) * H F x ^ m
          ≤ (1 - δ) ^ m * t ^ (-((m : ℝ) * (α - 1))) * H F x ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1mδ (Real.rpow_nonneg ht_pos.le _)) (pow_nonneg hHx_pos.le m)
        _ ≤ H F (t * x) ^ m := h1
    · have h1 := pow_le_pow_left₀ hH_nn hH_hi m
      rw [mul_pow, mul_pow, hpow_m] at h1
      calc H F (t * x) ^ m
          ≤ (1 + δ) ^ m * t ^ (-((m : ℝ) * (α - 1))) * H F x ^ m := h1
        _ ≤ (1 + ε) * t ^ (-((m : ℝ) * (α - 1))) * H F x ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1pδ (Real.rpow_nonneg ht_pos.le _)) (pow_nonneg hHx_pos.le m)

/-- Endpoint bounds at the transition `p = m * (α - 1) = 1` (`paper/summation.tex`, Subsection 4.2):
    letting `G(x) = ∫ u in x..critTime(x), H(u)^m`, both `x * H(x)^m / G(x) → 0` and
    `T(x) * H(T(x))^m / G(x) → 0` as `x → ∞`, and `0 < G(x)` eventually. -/
theorem p_eq_one_endpoint_littleO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α)
    (hp1 : (m : ℝ) * (α - 1) = 1)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let G := fun x : ℝ => ∫ u in x..Tfn x, H F u ^ m
    (∀ᶠ x in atTop, 0 < G x) ∧
    Tendsto (fun x => x * H F x ^ m / G x) atTop (𝓝 0) ∧
    Tendsto (fun x => Tfn x * H F (Tfn x) ^ m / G x) atTop (𝓝 0) := by
  intro F Tfn G
  have _ := hm
  have hanti : Antitone F := tail_antitone μ (B 0)
  have hF_nn : ∀ u, 0 ≤ F u := fun u => tail_nonneg μ (B 0) u
  have hH_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun u => H F u ^ m) volume a b :=
    fun a b ha hab => H_pow_intervalIntegrable hanti hF_nn m ha hab
  have hTx := critTime_div_x_tendsto_atTop hk hα hQ hF hlight
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  -- Helper: for any A > 1, eventually G(x) ≥ (1/2) * log A * x * H(x)^m AND G(x) ≥ (1/2) * log A * T(x) * H(T(x))^m
  have hlb_A : ∀ A : ℝ, 1 < A →
      ∀ᶠ x : ℝ in atTop,
        (1 / 2) * Real.log A * (x * H F x ^ m) ≤ G x ∧
        (1 / 2) * Real.log A * (Tfn x * H F (Tfn x) ^ m) ≤ G x := by
    intro A hA
    have hA_pos : 0 < A := by linarith
    have hunif1 := regularServiceTail_H_pow_uniform_compact (m := m) hα one_pos hA.le hanti hF (1 / 2) (by norm_num)
    have hunif2 := regularServiceTail_H_pow_uniform_compact (m := m) hα (inv_pos.mpr hA_pos)
      (inv_le_one_of_one_le₀ hA.le) hanti hF (1 / 2) (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF,
      hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      hT_atTop.eventually (regularServiceTail_pos hF),
      hTx.eventually (eventually_ge_atTop A),
      hunif1, hT_atTop.eventually hunif2] with x hx hFx hTx_pos hFTx hTx_geA hu1 hu2
    have hAx_le_T : A * x ≤ Tfn x := (le_div_iff₀ hx).mp hTx_geA
    have hx_le_TA : x ≤ Tfn x / A := (le_div_iff₀ hA_pos).mpr (by linarith)
    have hHx_nn : 0 ≤ H F x ^ m := pow_nonneg (mul_nonneg hx.le hFx.le) m
    have hHT_nn : 0 ≤ H F (Tfn x) ^ m := pow_nonneg (mul_nonneg hTx_pos.le hFTx.le) m
    constructor
    · -- Lower bound on [x, A * x] ⊆ [x, T(x)]
      have hmono_int : ∫ u in x..(A * x), H F u ^ m ≤ G x := by
        dsimp only [G]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (A * x) hx.le (by nlinarith))
          (hH_int (A * x) (Tfn x) (by positivity) hAx_le_T)]
        have hnn : 0 ≤ ∫ u in (A * x)..(Tfn x), H F u ^ m :=
          intervalIntegral.integral_nonneg hAx_le_T fun u hu =>
            pow_nonneg (mul_nonneg (le_trans (by positivity) hu.1) (hF_nn u)) m
        linarith
      have hsub_int : (1 / 2) * Real.log A * (x * H F x ^ m) ≤ ∫ u in x..(A * x), H F u ^ m := by
        have hcomp : (∫ u in x..(A * x), H F u ^ m) = x * ∫ t in (1 : ℝ)..A, H F (t * x) ^ m := by
          have h1 := intervalIntegral.integral_comp_mul_right (f := fun u => H F u ^ m) (a := (1 : ℝ)) (b := A) hx.ne'
          rw [one_mul] at h1
          have h2 := congrArg (x * ·) h1
          change x * ∫ t in (1 : ℝ)..A, H F (t * x) ^ m = x * (x⁻¹ * ∫ u in x..(A * x), H F u ^ m) at h2
          rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h2
          exact h2.symm
        rw [hcomp]
        have hint_inv : IntervalIntegrable (fun t : ℝ => (1 / 2) * t⁻¹ * H F x ^ m) volume 1 A :=
          (((continuousOn_inv₀.mono (fun t ht => by
            rw [Set.uIcc_of_le hA.le] at ht; exact ne_of_gt (lt_of_lt_of_le one_pos ht.1))).intervalIntegrable).const_mul (1 / 2)).mul_const _
        have hint_H : IntervalIntegrable (fun t : ℝ => H F (t * x) ^ m) volume 1 A := by
          have hanti_s : Antitone (fun t => F (t * x)) := fun a b hab => hanti (mul_le_mul_of_nonneg_right hab hx.le)
          have h1 := (H_pow_intervalIntegrable hanti_s (fun _ => hF_nn _) m zero_le_one hA.le).const_mul (x ^ m)
          exact h1.congr fun t _ => by unfold H; ring
        have hle := intervalIntegral.integral_mono_on hA.le hint_inv hint_H fun t ht => by
          have h1 := (hu1 t ht).1
          rw [hp1, Real.rpow_neg_one] at h1
          linarith
        have heval : ∫ t in (1 : ℝ)..A, (1 / 2) * t⁻¹ * H F x ^ m = (1 / 2) * Real.log A * H F x ^ m := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
            integral_inv_of_pos one_pos hA_pos, div_one]
        rw [heval] at hle
        have := mul_le_mul_of_nonneg_left hle hx.le
        linarith
      exact hsub_int.trans hmono_int
    · -- Lower bound on [T(x) / A, T(x)] ⊆ [x, T(x)]
      have hTA_pos : 0 < Tfn x / A := div_pos hTx_pos hA_pos
      have hmono_int : ∫ u in (Tfn x / A)..(Tfn x), H F u ^ m ≤ G x := by
        dsimp only [G]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (Tfn x / A) hx.le hx_le_TA)
          (hH_int (Tfn x / A) (Tfn x) hTA_pos.le (div_le_self hTx_pos.le hA.le))]
        have hnn : 0 ≤ ∫ u in x..(Tfn x / A), H F u ^ m :=
          intervalIntegral.integral_nonneg hx_le_TA fun u hu =>
            pow_nonneg (mul_nonneg (le_trans hx.le hu.1) (hF_nn u)) m
        linarith
      have hsub_int : (1 / 2) * Real.log A * (Tfn x * H F (Tfn x) ^ m) ≤ ∫ u in (Tfn x / A)..(Tfn x), H F u ^ m := by
        have hcomp : (∫ u in (Tfn x / A)..(Tfn x), H F u ^ m) = Tfn x * ∫ t in A⁻¹..(1 : ℝ), H F (t * Tfn x) ^ m := by
          have h1 := intervalIntegral.integral_comp_mul_right (f := fun u => H F u ^ m) (a := A⁻¹) (b := (1 : ℝ)) hTx_pos.ne'
          rw [one_mul, inv_mul_eq_div] at h1
          have h2 := congrArg (Tfn x * ·) h1
          change Tfn x * ∫ t in A⁻¹..(1 : ℝ), H F (t * Tfn x) ^ m = Tfn x * ((Tfn x)⁻¹ * ∫ u in (Tfn x / A)..(Tfn x), H F u ^ m) at h2
          rw [← mul_assoc, mul_inv_cancel₀ hTx_pos.ne', one_mul] at h2
          exact h2.symm
        rw [hcomp]
        have hAi_le1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA.le
        have hint_inv : IntervalIntegrable (fun t : ℝ => (1 / 2) * t⁻¹ * H F (Tfn x) ^ m) volume A⁻¹ 1 :=
          (((continuousOn_inv₀.mono (fun t ht => by
            rw [Set.uIcc_of_le hAi_le1] at ht; exact ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hA_pos) ht.1))).intervalIntegrable).const_mul (1 / 2)).mul_const _
        have hint_H : IntervalIntegrable (fun t : ℝ => H F (t * Tfn x) ^ m) volume A⁻¹ 1 := by
          have hanti_s : Antitone (fun t => F (t * Tfn x)) := fun a b hab => hanti (mul_le_mul_of_nonneg_right hab hTx_pos.le)
          have h1 := (H_pow_intervalIntegrable hanti_s (fun _ => hF_nn _) m (inv_nonneg.mpr hA_pos.le) hAi_le1).const_mul (Tfn x ^ m)
          exact h1.congr fun t _ => by unfold H; ring
        have hle := intervalIntegral.integral_mono_on hAi_le1 hint_inv hint_H fun t ht => by
          have h1 := (hu2 t ht).1
          rw [hp1, Real.rpow_neg_one] at h1
          linarith
        have heval : ∫ t in A⁻¹..(1 : ℝ), (1 / 2) * t⁻¹ * H F (Tfn x) ^ m = (1 / 2) * Real.log A * H F (Tfn x) ^ m := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
            integral_inv_of_pos (inv_pos.mpr hA_pos) one_pos, div_inv_eq_mul, one_mul]
        rw [heval] at hle
        have := mul_le_mul_of_nonneg_left hle hTx_pos.le
        linarith
      exact hsub_int.trans hmono_int
  have hG_pos : ∀ᶠ x in atTop, 0 < G x := by
    filter_upwards [hlb_A 2 (by norm_num), eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hx_pos hFx
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < (1 / 2) * Real.log 2 * (x * H F x ^ m) :=
      mul_pos (mul_pos (by norm_num) hlog2) (mul_pos hx_pos (pow_pos (mul_pos hx_pos hFx) m))
    linarith [hx.1]
  refine ⟨hG_pos, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set A : ℝ := Real.exp (2 / ε + 1)
    have hA_gt1 : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogA : 2 / ε < Real.log A := by dsimp only [A]; rw [Real.log_exp]; linarith
    have hev : ∀ᶠ x in atTop, dist (x * H F x ^ m / G x) 0 < ε := by
      filter_upwards [hlb_A A hA_gt1, hG_pos, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
        with x hx hGx hx_pos hFx
      have hnum_pos : 0 < x * H F x ^ m := mul_pos hx_pos (pow_pos (mul_pos hx_pos hFx) m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_pos.le hGx.le), div_lt_iff₀ hGx]
      have h1 : 1 < (1 / 2) * Real.log A * ε := by
        have := mul_lt_mul_of_pos_right hlogA hε
        have heq : (2 / ε) * ε = 2 := div_mul_cancel₀ 2 hε.ne'
        linarith
      have h2 : x * H F x ^ m < ((1 / 2) * Real.log A * ε) * (x * H F x ^ m) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right h1 hnum_pos
      have h3 : ((1 / 2) * Real.log A * ε) * (x * H F x ^ m) ≤ ε * G x := by
        have := mul_le_mul_of_nonneg_left hx.1 hε.le; linarith
      linarith
    exact eventually_atTop.mp hev
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set A : ℝ := Real.exp (2 / ε + 1)
    have hA_gt1 : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogA : 2 / ε < Real.log A := by dsimp only [A]; rw [Real.log_exp]; linarith
    have hev : ∀ᶠ x in atTop, dist (Tfn x * H F (Tfn x) ^ m / G x) 0 < ε := by
      filter_upwards [hlb_A A hA_gt1, hG_pos, hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        hT_atTop.eventually (regularServiceTail_pos hF)] with x hx hGx hTx_pos hFTx
      have hnum_pos : 0 < Tfn x * H F (Tfn x) ^ m := mul_pos hTx_pos (pow_pos (mul_pos hTx_pos hFTx) m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_pos.le hGx.le), div_lt_iff₀ hGx]
      have h1 : 1 < (1 / 2) * Real.log A * ε := by
        have := mul_lt_mul_of_pos_right hlogA hε
        have heq : (2 / ε) * ε = 2 := div_mul_cancel₀ 2 hε.ne'
        linarith
      have h2 : Tfn x * H F (Tfn x) ^ m < ((1 / 2) * Real.log A * ε) * (Tfn x * H F (Tfn x) ^ m) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right h1 hnum_pos
      have h3 : ((1 / 2) * Real.log A * ε) * (Tfn x * H F (Tfn x) ^ m) ≤ ε * G x := by
        have := mul_le_mul_of_nonneg_left hx.2 hε.le; linarith
      linarith
    exact eventually_atTop.mp hev

end ScaleRatios

section CriticalAgeLimit

/-- Countable discontinuity set for the monotone tail `u ↦ ν.real {f | u < supOnUnit f}`:
    almost every `t > r` is a continuity point of `z ↦ ν.real {f | z < t^(1/d) * supOnUnit f}` at `k * h`. -/
lemma ae_continuousAt_scaled_supOnUnit {α h r : ℝ} {k : ℕ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (hh : 0 < h) (hr : 0 < r) (hC : CriticalLaw α ν) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi r)),
      ContinuousAt (fun z : ℝ => ν.real {f | z < t ^ (1 / min α 2) * supOnUnit f}) ((k : ℝ) * h) := by
  haveI : IsProbabilityMeasure ν := hC.1
  set d : ℝ := min α 2
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkh_pos : 0 < (k : ℝ) * h := mul_pos hk_pos hh
  let g : ℝ → ℝ := fun u => ν.real {f | u < supOnUnit f}
  have hg_anti : Antitone g := fun u₁ u₂ hle =>
    measureReal_mono fun f hf => lt_of_le_of_lt hle hf
  have hcount : {u : ℝ | ¬ ContinuousAt g u}.Countable := hg_anti.countable_not_continuousAt
  -- Map t ↦ (k * h) * t ^ (-1 / d) is injective on (0, ∞), so preimage of discontinuity set is countable!
  let ψ : ℝ → ℝ := fun t => (k : ℝ) * h * t ^ (-(1 / d))
  have hψ_inj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ ^ (-(1 / d)) = t₂ ^ (-(1 / d)) := mul_left_cancel₀ hkh_pos.ne' heq
    have h2 : t₁ ^ (1 / d) = t₂ ^ (1 / d) := by
      rw [Real.rpow_neg (Set.mem_Ioi.mp ht₁).le, Real.rpow_neg (Set.mem_Ioi.mp ht₂).le] at h1
      exact inv_inj.mp h1
    have h3 := congrArg (fun y : ℝ => y ^ d) h2
    change (t₁ ^ (1 / d)) ^ d = (t₂ ^ (1 / d)) ^ d at h3
    rw [← Real.rpow_mul (Set.mem_Ioi.mp ht₁).le, ← Real.rpow_mul (Set.mem_Ioi.mp ht₂).le,
      one_div_mul_cancel hd.ne', Real.rpow_one, Real.rpow_one] at h3
    exact h3
  have hbad_count : ({t : ℝ | r < t ∧ ¬ ContinuousAt g (ψ t)}).Countable := by
    have hsub : ψ '' {t : ℝ | r < t ∧ ¬ ContinuousAt g (ψ t)} ⊆ {u : ℝ | ¬ ContinuousAt g u} := by
      rintro _ ⟨t, ht, rfl⟩; exact ht.2
    haveI : Countable (ψ '' {t : ℝ | r < t ∧ ¬ ContinuousAt g (ψ t)}) := (hcount.mono hsub).to_subtype
    exact Set.countable_coe_iff.mp (Function.Injective.countable
      (f := fun t : {t : ℝ | r < t ∧ ¬ ContinuousAt g (ψ t)} =>
        (⟨ψ t.1, ⟨t.1, t.2, rfl⟩⟩ : ψ '' {t : ℝ | r < t ∧ ¬ ContinuousAt g (ψ t)}))
      fun a b h => Subtype.ext (hψ_inj (lt_trans hr a.2.1) (lt_trans hr b.2.1) (congrArg Subtype.val h)))
  have hnull : volume {t : ℝ | r < t ∧ ¬ ContinuousAt g (ψ t)} = 0 := hbad_count.measure_zero volume
  have hae : ∀ᵐ t : ℝ ∂volume, ¬ (r < t ∧ ¬ ContinuousAt g (ψ t)) := ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with t ht htr
  have hcont_ψ : ContinuousAt g (ψ t) := by
    by_contra hc; exact ht ⟨htr, hc⟩
  have ht_pos : 0 < t := lt_trans hr htr
  have htd_pos : 0 < t ^ (1 / d) := Real.rpow_pos_of_pos ht_pos _
  -- Show (fun z => ν.real {f | z < t^(1/d) * supOnUnit f}) = fun z => g (z * t^(-1/d))
  have heq_fn : (fun z : ℝ => ν.real {f | z < t ^ (1 / d) * supOnUnit f}) =
      fun z : ℝ => g (z * t ^ (-(1 / d))) := by
    funext z; dsimp only [g]; congr 1; ext f
    simp only [Set.mem_setOf_eq]
    rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, div_lt_iff₀ htd_pos, mul_comm]
  rw [heq_fn]
  have hmul_cont : ContinuousAt (fun z : ℝ => z * t ^ (-(1 / d))) ((k : ℝ) * h) :=
    continuousAt_id.mul continuousAt_const
  exact ContinuousAt.comp (f := fun z : ℝ => z * t ^ (-(1 / d))) (g := g) hcont_ψ hmul_cont

/-- Critical-age Riemann convergence (`paper/summation.tex`, `\eqref{eq:kr}`):
    for any fixed `0 < r < 1` and `h > 0`,
    `Sband (fun n => r * critTime x ≤ n) h x / H(critTime x)^m → K_int ν α k p h r`. -/
theorem critical_age_sum_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α h r : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α) (hh : 0 < h) (hr : 0 < r)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hC : CriticalLaw α ν) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let p := (m : ℝ) * (α - 1)
    Tendsto (fun x : ℝ =>
        Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m)
      atTop (𝓝 (K_int ν α k p h r)) := by
  haveI : IsProbabilityMeasure ν := hC.1
  set F := tail μ (B 0)
  set Tfn := critTime μ A B α k
  set β : ℝ := α - 1
  set p : ℝ := (m : ℝ) * β
  set d : ℝ := min α 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hp : 0 < p := mul_pos (by exact_mod_cast hm) hβ
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hanti : Antitone F := tail_antitone μ (B 0)
  have hF_nn : ∀ u, 0 ≤ F u := fun u => tail_nonneg μ (B 0) u
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  -- Use sequential characterization via contradiction (Metric.tendsto_atTop)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Extract a sequence x : ℕ → ℝ with x i → ∞ and dist (ratio (x i)) (K_int ...) ≥ ε
  have hseq : ∀ i : ℕ, ∃ y : ℝ, max (i : ℝ) 1 ≤ y ∧
      ε ≤ dist (Sband μ k m A B (fun n => r * Tfn y ≤ (n : ℝ)) h y / H F (Tfn y) ^ m)
        (K_int ν α k p h r) := fun i => hnot (max (i : ℝ) 1)
  choose x hx_ge hx_bad using hseq
  have hx_atTop : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (le_max_left _ _) (hx_ge i)) tendsto_natCast_atTop_atTop
  have hTi_atTop : Tendsto (fun i => Tfn (x i)) atTop atTop := hT_atTop.comp hx_atTop
  -- Step function f_i(t) = (H(n)/H(T_i))^m * (T_i / n) * critProb μ k n A B h (x i) for n = ⌈t * T_i⌉₊
  let f : ℕ → ℝ → ℝ := fun i t =>
    let n : ℕ := ⌈t * Tfn (x i)⌉₊
    if r < t ∧ 1 ≤ n ∧ 0 < Tfn (x i) ∧ 0 < H F (Tfn (x i)) then
      (H F (n : ℝ) / H F (Tfn (x i))) ^ m * (Tfn (x i) / (n : ℝ)) * critProb μ k n A B h (x i)
    else 0
  let f_lim : ℝ → ℝ := fun t => t ^ (-p - 1) * ν.real {g | (k : ℝ) * h < t ^ (1 / d) * supOnUnit g}
  -- Potter dominating bound on Set.Ioi r: ∃ C_dom, ∀ᶠ i, ∀ t > r, |f i t| ≤ C_dom * t^(-1 - p/2)
  set ζ : ℝ := β / 2
  have hζ : 0 < ζ := by positivity
  obtain ⟨y₀, hy₀_pos, _, _, C_pot, hC_pot_pos, hpot⟩ := regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  -- Compact uniform bound on [r / 2, max (2 * r) 2] for H(t * T)^m / H(T)^m
  have hunif_comp := regularServiceTail_H_pow_uniform_compact (m := m) hα (by positivity : 0 < r / 2)
    (by linarith [le_max_left (2 * r) 2] : r / 2 ≤ max (2 * r) 2) hanti hF (1 / 2) (by norm_num)
  set C_dom : ℝ := max (2 * (3 / 2) * (r / 2) ^ (-p - 1) * (max (2 * r) 2) ^ (1 + p / 2))
    (C_pot ^ m)
  -- Build clean integrable dominating bound on Set.Ioi r: C_dom * t^(-1 - p/2)
  have hdom_int : IntegrableOn (fun t : ℝ => C_dom * t ^ (-1 - p / 2)) (Set.Ioi r) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -1 - p / 2) (c := r) (by linarith) hr).const_mul C_dom
  -- Measurability of each f i on Set.Ioi r (piecewise constant on Ioc ((n-1)/T) (n/T)!)
  have hf_meas : ∀ i : ℕ, AEStronglyMeasurable (f i) (volume.restrict (Set.Ioi r)) := fun i => by
    have hceil_m : Measurable (fun t : ℝ => ⌈t * Tfn (x i)⌉₊) := by
      refine measurable_to_countable' fun n => ?_
      have h1 : (fun t : ℝ => ⌈t * Tfn (x i)⌉₊) ⁻¹' {n} =
          if n = 0 then {t : ℝ | t * Tfn (x i) ≤ 0}
          else {t : ℝ | ((n - 1 : ℕ) : ℝ) < t * Tfn (x i) ∧ t * Tfn (x i) ≤ (n : ℝ)} := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        split_ifs with hn0
        · subst hn0; exact Nat.ceil_eq_zero
        · simp only [Set.mem_setOf_eq]
          constructor
          · intro heq; rw [← heq]
            exact ⟨Nat.lt_ceil.mp (by omega), Nat.le_ceil _⟩
          · rintro ⟨hlo, hhi⟩
            have h1' : n - 1 < ⌈t * Tfn (x i)⌉₊ := Nat.lt_ceil.mpr hlo
            have h2' : ⌈t * Tfn (x i)⌉₊ ≤ n := Nat.ceil_le.mpr hhi
            omega
      rw [h1]
      split_ifs
      · exact measurableSet_le (measurable_id.mul measurable_const) measurable_const
      · exact (measurableSet_lt measurable_const (measurable_id.mul measurable_const)).inter
          (measurableSet_le (measurable_id.mul measurable_const) measurable_const)
    have hfn_m : Measurable (fun n : ℕ =>
        if 1 ≤ n ∧ 0 < Tfn (x i) ∧ 0 < H F (Tfn (x i)) then
          (H F (n : ℝ) / H F (Tfn (x i))) ^ m * (Tfn (x i) / (n : ℝ)) * critProb μ k n A B h (x i)
        else 0) := measurable_of_countable _
    have hcomp_m : Measurable (fun t : ℝ =>
        if r < t then
          (if 1 ≤ ⌈t * Tfn (x i)⌉₊ ∧ 0 < Tfn (x i) ∧ 0 < H F (Tfn (x i)) then
            (H F (⌈t * Tfn (x i)⌉₊ : ℝ) / H F (Tfn (x i))) ^ m *
              (Tfn (x i) / (⌈t * Tfn (x i)⌉₊ : ℝ)) * critProb μ k ⌈t * Tfn (x i)⌉₊ A B h (x i)
          else 0)
        else 0) :=
      (hfn_m.comp hceil_m).ite measurableSet_Ioi measurable_const
    refine hcomp_m.aestronglyMeasurable.congr (ae_of_all _ fun t => ?_)
    dsimp only [f]; by_cases h1 : r < t <;> simp [h1]
  -- Pointwise a.e. convergence f i t → f_lim t on Set.Ioi r!
  have hf_ae_lim : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi r)), Tendsto (fun i => f i t) atTop (𝓝 (f_lim t)) := by
    filter_upwards [ae_continuousAt_scaled_supOnUnit hk hα hh hr hC, ae_restrict_mem measurableSet_Ioi]
      with t hcont htr
    have ht_pos : 0 < t := lt_trans hr htr
    let Nseq : ℕ → ℕ := fun i => ⌈t * Tfn (x i)⌉₊
    have hN_lim : Tendsto (fun i => (Nseq i : ℝ) / Tfn (x i)) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [add_zero] using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hTi_atTop)) ?_ ?_
      · filter_upwards [hTi_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with i hTi
        exact (le_div_iff₀ hTi).mpr (Nat.le_ceil _)
      · filter_upwards [hTi_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with i hTi
        have hlt : (Nseq i : ℝ) ≤ t * Tfn (x i) + 1 := (Nat.ceil_lt_add_one (mul_nonneg ht_pos.le hTi.le)).le
        calc (Nseq i : ℝ) / Tfn (x i) ≤ (t * Tfn (x i) + 1) / Tfn (x i) := div_le_div_of_nonneg_right hlt hTi.le
          _ = t + (Tfn (x i))⁻¹ := by rw [add_div, mul_div_cancel_right₀ _ hTi.ne', one_div]
    -- 1. critProb μ k (Nseq i) A B h (x i) → ν.real {k*h < t^(1/d) * supOnUnit}
    have hcrit_lim : Tendsto (fun i => critProb μ k (Nseq i) A B h (x i)) atTop
        (𝓝 (ν.real {g | (k : ℝ) * h < t ^ (1 / d) * supOnUnit g})) := by
      have hN1_lim : Tendsto (fun i => ((Nseq i - 1 : ℕ) : ℝ) / Tfn (x i)) atTop (𝓝 t) := by
        have h1 := hN_lim.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hTi_atTop)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [hTi_atTop.eventually (eventually_gt_atTop (1 / t))] with i hTi
        have h1le : 1 ≤ Nseq i := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
          (by have := mul_lt_mul_of_pos_left hTi ht_pos; rw [mul_one_div_cancel ht_pos.ne'] at this; linarith) |>.ne')
        rw [Nat.cast_sub h1le, Nat.cast_one, sub_div]
      exact critical_weak_limit_at_cont hk hα ht_pos hQ hF hlight hC hx_atTop hN1_lim hcont
    -- 2. (H(Nseq i) / H(T_i))^m → t^(-p) by uniform compact convergence on [t/2, 2t]
    have hH_lim : Tendsto (fun i => (H F (Nseq i : ℝ) / H F (Tfn (x i))) ^ m) atTop (𝓝 (t ^ (-p))) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hunif_t := regularServiceTail_H_pow_uniform_compact (m := m) hα (by positivity : 0 < t / 2)
        (by linarith : t / 2 ≤ 2 * t) hanti hF
      -- Use continuity of u ↦ u^(-p) at t
      have hcont_pow : ContinuousAt (fun u : ℝ => u ^ (-p)) t :=
        Real.continuousAt_rpow_const t (-p) (Or.inl ht_pos.ne')
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_pow (η / 2) (by positivity)
      set δ_u : ℝ := min (η / (2 * (t ^ (-p) + η / 2 + 1))) (1 / 2)
      have hδ_u_pos : 0 < δ_u := lt_min (by positivity) (by norm_num)
      have hev_all := ((hN_lim.eventually (Metric.ball_mem_nhds t (lt_min hδ₁_pos (by positivity : 0 < t / 2)))).and
        (hTi_atTop.eventually (hunif_t δ_u hδ_u_pos))).and
        (hTi_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and (regularServiceTail_pos hF)))
      rcases eventually_atTop.mp hev_all with ⟨I₀, hI₀⟩
      refine ⟨I₀, fun i hi => ?_⟩
      rcases hI₀ i hi with ⟨⟨hu_ball, hu_unif⟩, ⟨hTi_pos, hFTi_pos⟩⟩
      set u := (Nseq i : ℝ) / Tfn (x i)
      have hu_dist : |u - t| < min δ₁ (t / 2) := by simpa [Real.dist_eq] using hu_ball
      have hu_mem : u ∈ Set.Icc (t / 2) (2 * t) := by
        have h1 : |u - t| < t / 2 := lt_of_lt_of_le hu_dist (min_le_right _ _)
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      have hu_pow_close : |u ^ (-p) - t ^ (-p)| < η / 2 := by
        have := hδ₁ (show dist u t < δ₁ by simpa [Real.dist_eq] using lt_of_lt_of_le hu_dist (min_le_left _ _))
        simpa [Real.dist_eq] using this
      have hu_bd := hu_unif u hu_mem
      have huT : u * Tfn (x i) = (Nseq i : ℝ) := div_mul_cancel₀ _ hTi_pos.ne'
      rw [huT] at hu_bd
      have hHTi_pos : 0 < H F (Tfn (x i)) := mul_pos hTi_pos hFTi_pos
      have hHTm_pos : 0 < H F (Tfn (x i)) ^ m := pow_pos hHTi_pos m
      have hlo : (1 - δ_u) * u ^ (-p) ≤ (H F (Nseq i : ℝ) / H F (Tfn (x i))) ^ m := by
        rw [div_pow, le_div_iff₀ hHTm_pos]; exact hu_bd.1
      have hhi : (H F (Nseq i : ℝ) / H F (Tfn (x i))) ^ m ≤ (1 + δ_u) * u ^ (-p) := by
        rw [div_pow, div_le_iff₀ hHTm_pos]; exact hu_bd.2
      have hup_le : u ^ (-p) ≤ t ^ (-p) + η / 2 + 1 := by linarith [(abs_lt.mp hu_pow_close).2]
      have hup_nn : 0 ≤ u ^ (-p) := Real.rpow_nonneg (by linarith [hu_mem.1]) _
      have hδu_mul : δ_u * u ^ (-p) ≤ η / 2 := by
        have h1 : δ_u ≤ η / (2 * (t ^ (-p) + η / 2 + 1)) := min_le_left _ _
        calc δ_u * u ^ (-p) ≤ (η / (2 * (t ^ (-p) + η / 2 + 1))) * (t ^ (-p) + η / 2 + 1) :=
              mul_le_mul h1 hup_le hup_nn (by positivity)
          _ = η / 2 := by field_simp [(by positivity : 0 < t ^ (-p) + η / 2 + 1).ne']
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(abs_lt.mp hu_pow_close).1], by linarith [(abs_lt.mp hu_pow_close).2]⟩
    -- 3. T_i / Nseq i → t⁻¹
    have hinv_lim : Tendsto (fun i => Tfn (x i) / (Nseq i : ℝ)) atTop (𝓝 t⁻¹) := by
      have h1 := hN_lim.inv₀ ht_pos.ne'
      exact h1.congr fun i => by rw [inv_div]
    have hprod := (hH_lim.mul hinv_lim).mul hcrit_lim
    have hlim_eq : t ^ (-p) * t⁻¹ * ν.real {g | (k : ℝ) * h < t ^ (1 / d) * supOnUnit g} = f_lim t := by
      dsimp only [f_lim]; congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; rfl
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hTi_atTop.eventually (eventually_gt_atTop (max (1 / t) 1)),
      hTi_atTop.eventually (regularServiceTail_pos hF)] with i hTi hFTi
    have hTi_pos : 0 < Tfn (x i) := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hTi.le)
    have hN1 : 1 ≤ Nseq i := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ht_pos hTi_pos) |>.ne')
    have hHTi_pos : 0 < H F (Tfn (x i)) := mul_pos hTi_pos hFTi
    dsimp only [f]; rw [if_pos ⟨htr, hN1, hTi_pos, hHTi_pos⟩]
  -- Eventual uniform dominating bound |f i t| ≤ C_dom * t^(-1 - p/2) on Set.Ioi r!
  have hf_dom_ev : ∀ᶠ i : ℕ in atTop, ∀ t ∈ Set.Ioi r, ‖f i t‖ ≤ C_dom * t ^ (-1 - p / 2) := by
    filter_upwards [hTi_atTop.eventually (eventually_ge_atTop (max (max y₀ (2 / r)) 1)),
      hTi_atTop.eventually (regularServiceTail_pos hF),
      hTi_atTop.eventually hunif_comp] with i hTi_ge hFTi hcomp
    have hTi_y0 : y₀ ≤ Tfn (x i) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hTi_ge)
    have hTi_2r : 2 / r ≤ Tfn (x i) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hTi_ge)
    have hTi_pos : 0 < Tfn (x i) := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hTi_ge)
    have hHTi_pos : 0 < H F (Tfn (x i)) := mul_pos hTi_pos hFTi
    intro t ht
    have ht_pos : 0 < t := lt_trans hr ht
    set n : ℕ := ⌈t * Tfn (x i)⌉₊
    have hn_ge_tT : t * Tfn (x i) ≤ (n : ℝ) := Nat.le_ceil _
    have hn_le_2tT : (n : ℝ) ≤ 2 * t * Tfn (x i) := by
      have h1 : (n : ℝ) ≤ t * Tfn (x i) + 1 := (Nat.ceil_lt_add_one (mul_nonneg ht_pos.le hTi_pos.le)).le
      have h2 : 1 ≤ t * Tfn (x i) := by
        have := mul_le_mul_of_nonneg_left hTi_2r ht_pos.le
        have h3 : r * (2 / r) = 2 := mul_div_cancel₀ 2 hr.ne'
        have ht_gt : r < t := ht
        nlinarith only [this, h3, ht_gt, hr, hTi_2r]
      nlinarith only [h1, h2]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ht_pos hTi_pos) |>.ne')
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hfi_eq : f i t = (H F (n : ℝ) / H F (Tfn (x i))) ^ m * (Tfn (x i) / (n : ℝ)) * critProb μ k n A B h (x i) := by
      dsimp only [f]; rw [if_pos ⟨ht, hn1, hTi_pos, hHTi_pos⟩]
    rw [hfi_eq]
    have hfi_nn : 0 ≤ (H F (n : ℝ) / H F (Tfn (x i))) ^ m * (Tfn (x i) / (n : ℝ)) * critProb μ k n A B h (x i) :=
      mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg hn_pos.le (hF_nn _)) hHTi_pos.le) m)
        (div_nonneg hTi_pos.le hn_pos.le)) measureReal_nonneg
    rw [Real.norm_of_nonneg hfi_nn]
    have hcrit_le1 : critProb μ k n A B h (x i) ≤ 1 := by
      unfold critProb; rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hTi_div_n : Tfn (x i) / (n : ℝ) ≤ t⁻¹ := by
      rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ ht_pos]; linarith
    set u : ℝ := (n : ℝ) / Tfn (x i)
    have hu_ge_t : t ≤ u := (le_div_iff₀ hTi_pos).mpr hn_ge_tT
    have hu_le_2t : u ≤ 2 * t := (div_le_iff₀ hTi_pos).mpr hn_le_2tT
    have huT : u * Tfn (x i) = (n : ℝ) := div_mul_cancel₀ _ hTi_pos.ne'
    by_cases hu1 : u ≤ max (2 * r) 2
    · -- Compact case u ∈ [r / 2, max (2 * r) 2]
      have ht_gt : r < t := ht
      have hu_mem : u ∈ Set.Icc (r / 2) (max (2 * r) 2) := ⟨by linarith, hu1⟩
      have hbd := (hcomp u hu_mem).2
      rw [huT] at hbd
      have hH_le : (H F (n : ℝ) / H F (Tfn (x i))) ^ m ≤ (3 / 2) * (r / 2) ^ (-p) := by
        rw [div_pow, div_le_iff₀ (pow_pos hHTi_pos m)]
        have hup : u ^ (-p) ≤ (r / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_mem.1 (neg_nonpos.mpr hp.le)
        calc H F (n : ℝ) ^ m ≤ (1 + 1 / 2) * u ^ (-p) * H F (Tfn (x i)) ^ m := hbd
          _ ≤ (3 / 2) * (r / 2) ^ (-p) * H F (Tfn (x i)) ^ m := by
              have h1 : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
              rw [h1]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup (by norm_num)) (pow_nonneg hHTi_pos.le m)
      have ht_le_max : t ≤ max (2 * r) 2 := le_trans hu_ge_t hu1
      have h1_le_t : (max (2 * r) 2) ^ (-1 - p / 2) ≤ t ^ (-1 - p / 2) :=
        Real.rpow_le_rpow_of_nonpos ht_pos ht_le_max (by linarith)
      have hinv_le : t⁻¹ ≤ (r / 2) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]; exact inv_anti₀ (by positivity) (by linarith)
      have hprod_le : (3 / 2) * (r / 2) ^ (-p) * t⁻¹ ≤
          (2 * (3 / 2) * (r / 2) ^ (-p - 1) * (max (2 * r) 2) ^ (1 + p / 2)) * t ^ (-1 - p / 2) := by
        have hpow_r : (r / 2) ^ (-p) * (r / 2) ^ (-(1 : ℝ)) = (r / 2) ^ (-p - 1) := by
          rw [← Real.rpow_add (by positivity)]; rfl
        have hcancel : (max (2 * r) 2) ^ (1 + p / 2) * (max (2 * r) 2) ^ (-1 - p / 2) = 1 := by
          rw [← Real.rpow_add (lt_of_lt_of_le (by positivity) (le_max_left (2 * r) 2)),
            show 1 + p / 2 + (-1 - p / 2) = 0 by ring, Real.rpow_zero]
        calc (3 / 2) * (r / 2) ^ (-p) * t⁻¹
            ≤ (3 / 2) * (r / 2) ^ (-p) * (r / 2) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = (3 / 2) * (r / 2) ^ (-p - 1) * 1 := by rw [mul_assoc, hpow_r, mul_one]
          _ ≤ (2 * (3 / 2) * (r / 2) ^ (-p - 1)) * ((max (2 * r) 2) ^ (1 + p / 2) * (max (2 * r) 2) ^ (-1 - p / 2)) := by
              rw [hcancel, mul_one]; nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < r / 2) (-p - 1)]
          _ ≤ (2 * (3 / 2) * (r / 2) ^ (-p - 1)) * ((max (2 * r) 2) ^ (1 + p / 2) * t ^ (-1 - p / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_le_t (by positivity)) (by positivity)
          _ = (2 * (3 / 2) * (r / 2) ^ (-p - 1) * (max (2 * r) 2) ^ (1 + p / 2)) * t ^ (-1 - p / 2) := by ring
      calc (H F (n : ℝ) / H F (Tfn (x i))) ^ m * (Tfn (x i) / (n : ℝ)) * critProb μ k n A B h (x i)
          ≤ ((3 / 2) * (r / 2) ^ (-p)) * t⁻¹ * 1 :=
            mul_le_mul (mul_le_mul hH_le hTi_div_n (by positivity) (by positivity)) hcrit_le1 measureReal_nonneg (by positivity)
        _ = (3 / 2) * (r / 2) ^ (-p) * t⁻¹ := mul_one _
        _ ≤ (2 * (3 / 2) * (r / 2) ^ (-p - 1) * (max (2 * r) 2) ^ (1 + p / 2)) * t ^ (-1 - p / 2) := hprod_le
        _ ≤ C_dom * t ^ (-1 - p / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
    · -- Tail case u > max (2 * r) 2 ≥ 2 > 1: Potter upper bound!
      push Not at hu1
      have hu_ge1 : 1 ≤ u := le_trans (by norm_num) (le_trans (le_max_right (2 * r) 2) hu1.le)
      have hpot_u := (hpot (Tfn (x i)) hTi_y0 u hu_ge1).2
      rw [huT, div_le_iff₀ hFTi] at hpot_u
      have hH_le : H F (n : ℝ) / H F (Tfn (x i)) ≤ C_pot * u ^ (-(β / 2)) := by
        rw [div_le_iff₀ hHTi_pos]; unfold H
        have h1 : u * u ^ (-α + ζ) = u ^ (-(β / 2)) := by
          rw [← Real.rpow_one_add' (by linarith) (by dsimp only [ζ, β]; linarith)]
          congr 1; dsimp only [ζ, β]; ring
        calc (n : ℝ) * F (n : ℝ)
            ≤ (n : ℝ) * (C_pot * u ^ (-α + ζ) * F (Tfn (x i))) := mul_le_mul_of_nonneg_left hpot_u hn_pos.le
          _ = C_pot * (u * u ^ (-α + ζ)) * (Tfn (x i) * F (Tfn (x i))) := by
              dsimp only [u]; field_simp [hTi_pos.ne']
          _ = C_pot * u ^ (-(β / 2)) * (Tfn (x i) * F (Tfn (x i))) := by rw [h1]
      have hHm_le : (H F (n : ℝ) / H F (Tfn (x i))) ^ m ≤ C_pot ^ m * t ^ (-(p / 2)) := by
        have h1 := pow_le_pow_left₀ (div_nonneg (mul_nonneg hn_pos.le (hF_nn _)) hHTi_pos.le) hH_le m
        rw [mul_pow, ← Real.rpow_natCast (u ^ (-(β / 2))) m, ← Real.rpow_mul (by linarith),
          show -(β / 2) * (m : ℝ) = -(p / 2) by dsimp only [p]; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht_pos hu_ge_t (by linarith)) (pow_nonneg hC_pot_pos.le m))
      have hpow_t : t ^ (-(p / 2)) * t⁻¹ = t ^ (-1 - p / 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
      have hCpot_le : C_pot ^ m ≤ C_dom := le_max_right _ _
      calc (H F (n : ℝ) / H F (Tfn (x i))) ^ m * (Tfn (x i) / (n : ℝ)) * critProb μ k n A B h (x i)
          ≤ (C_pot ^ m * t ^ (-(p / 2))) * t⁻¹ * 1 :=
            mul_le_mul (mul_le_mul hHm_le hTi_div_n (by positivity) (by positivity)) hcrit_le1 measureReal_nonneg (by positivity)
        _ = C_pot ^ m * t ^ (-1 - p / 2) := by rw [mul_one, mul_assoc, hpow_t]
        _ ≤ C_dom * t ^ (-1 - p / 2) := mul_le_mul_of_nonneg_right hCpot_le (Real.rpow_nonneg ht_pos.le _)
  -- Step 4: Compare ∫ t in Ioi r, f i t with Sband (n ≥ r * T_i) / H(T_i)^m (difference is at most 1 boundary term → 0!)
  have hDCT : Tendsto (fun i => ∫ t in Set.Ioi r, f i t) atTop (𝓝 (K_int ν α k p h r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C_dom * t ^ (-1 - p / 2))
      (Eventually.of_forall hf_meas)
      (by filter_upwards [hf_dom_ev] with i hi; exact ae_restrict_of_forall_mem measurableSet_Ioi hi)
      hdom_int
      hf_ae_lim
  -- Compute exact integral of the step function f i on Set.Ioi r
  have hint_diff : Tendsto (fun i =>
      |Sband μ k m A B (fun n => r * Tfn (x i) ≤ (n : ℝ)) h (x i) / H F (Tfn (x i)) ^ m -
        ∫ t in Set.Ioi r, f i t|) atTop (𝓝 0) := by
    -- On each Ioc ((n - 1)/T_i) (n/T_i) for n > ⌈r * T_i⌉₊, f i is constant = term(n),
    -- so ∫_{Ioi r} f i = ∑_{n > ⌈r * T_i⌉₊} term(n) / T_i + partial cell at n₀ = ⌈r * T_i⌉₊!
    -- Therefore |Sband / H(T_i)^m - ∫_{Ioi r} f i| ≤ 2 * term(n₀) / T_i = O(1 / T_i) → 0!
    have hdom0 : Tendsto (fun i => 2 * ((3 / 2) * (r / 2) ^ (-p) * (2 / r)) / Tfn (x i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hTi_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hdom0
    filter_upwards [hTi_atTop.eventually (eventually_ge_atTop (max (4 / r) 2)),
      hTi_atTop.eventually (regularServiceTail_pos hF),
      hTi_atTop.eventually hunif_comp,
      hf_dom_ev] with i hTi_ge hFTi hcomp hdom_i
    set Ti := Tfn (x i)
    have hTi_4r : 4 / r ≤ Ti := le_trans (le_max_left _ _) hTi_ge
    have hTi_2 : 2 ≤ Ti := le_trans (le_max_right _ _) hTi_ge
    have hTi_pos : 0 < Ti := by linarith
    have hHTi_pos : 0 < H F Ti := mul_pos hTi_pos hFTi
    have hHTim_pos : 0 < H F Ti ^ m := pow_pos hHTi_pos m
    -- Decompose Set.Ioi r into Ioc r (n₀ / Ti) ∪ ⋃_{d : ℕ} Ioc ((n₀ + d)/Ti) ((n₀ + d + 1)/Ti) where n₀ = ⌈r * Ti⌉₊
    set n₀ : ℕ := ⌈r * Ti⌉₊
    have hn₀_ge : r * Ti ≤ (n₀ : ℝ) := Nat.le_ceil _
    have hn₀_lt : (n₀ : ℝ) < r * Ti + 1 := Nat.ceil_lt_add_one (mul_nonneg hr.le hTi_pos.le)
    have hn₀_pos : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hr hTi_pos) |>.ne')
    let c : ℕ → ℝ := fun n =>
      (H F (n : ℝ) / H F Ti) ^ m * (Ti / (n : ℝ)) * critProb μ k n A B h (x i)
    have hc_eq_term : ∀ n : ℕ, 1 ≤ n →
        c n / Ti = ((H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h (x i)) / H F Ti ^ m := fun n _ => by
      dsimp only [c]; rw [div_pow]; field_simp [hTi_pos.ne', hHTim_pos.ne']
    -- Integral of f i on Set.Ioi (n₀ / Ti) equals ∑'_{d : ℕ} c (n₀ + 1 + d) / Ti
    have hfi_int : IntegrableOn (f i) (Set.Ioi r) volume :=
      hdom_int.mono' (hf_meas i) (ae_restrict_of_forall_mem measurableSet_Ioi hdom_i)
    have hdecomp_tail : Set.Ioi ((n₀ : ℝ) / Ti) =
        ⋃ d : ℕ, Set.Ioc (((n₀ + d : ℕ) : ℝ) / Ti) (((n₀ + d + 1 : ℕ) : ℝ) / Ti) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro ht
        have hlt : (n₀ : ℝ) < t * Ti := (div_lt_iff₀ hTi_pos).mp ht
        set k' : ℕ := ⌈t * Ti⌉₊
        have hk'_gt : n₀ < k' := Nat.lt_ceil.mpr hlt
        refine ⟨k' - n₀ - 1, ?_, ?_⟩
        · have h1 : (k' - 1 : ℕ) < t * Ti := by
            have := Nat.lt_ceil.mp (show k' - 1 < ⌈t * Ti⌉₊ by omega)
            exact this
          have h2 : n₀ + (k' - n₀ - 1) = k' - 1 := by omega
          rw [h2, div_lt_iff₀ hTi_pos]; exact h1
        · have h2 : n₀ + (k' - n₀ - 1) + 1 = k' := by omega
          rw [h2, le_div_iff₀ hTi_pos]; exact Nat.le_ceil _
      · rintro ⟨d, h1, _⟩
        have hle : ((n₀ : ℝ) / Ti) ≤ (((n₀ + d : ℕ) : ℝ) / Ti) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right n₀ d) hTi_pos.le
        exact lt_of_le_of_lt hle h1
    have hdisj_tail : Pairwise (Function.onFun Disjoint fun d : ℕ =>
        Set.Ioc (((n₀ + d : ℕ) : ℝ) / Ti) (((n₀ + d + 1 : ℕ) : ℝ) / Ti)) := by
      intro d₁ d₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro t ht₁ ht₂
      simp only [Set.mem_Ioc] at ht₁ ht₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (((n₀ + d₁ + 1 : ℕ) : ℝ) / Ti) ≤ (((n₀ + d₂ : ℕ) : ℝ) / Ti) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n₀ + d₁ + 1 ≤ n₀ + d₂)) hTi_pos.le
        linarith
      · have : (((n₀ + d₂ + 1 : ℕ) : ℝ) / Ti) ≤ (((n₀ + d₁ : ℕ) : ℝ) / Ti) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n₀ + d₂ + 1 ≤ n₀ + d₁)) hTi_pos.le
        linarith
    have htail_sub : Set.Ioi ((n₀ : ℝ) / Ti) ⊆ Set.Ioi r :=
      Set.Ioi_subset_Ioi ((le_div_iff₀ hTi_pos).mpr hn₀_ge)
    have hint_cell : ∀ d : ℕ,
        ∫ t in Set.Ioc (((n₀ + d : ℕ) : ℝ) / Ti) (((n₀ + d + 1 : ℕ) : ℝ) / Ti), f i t =
          c (n₀ + 1 + d) / Ti := fun d => by
      have hconst : Set.EqOn (f i) (fun _ => c (n₀ + 1 + d))
          (Set.Ioc (((n₀ + d : ℕ) : ℝ) / Ti) (((n₀ + d + 1 : ℕ) : ℝ) / Ti)) := fun t ht => by
        have ht1 : ((n₀ + d : ℕ) : ℝ) < t * Ti := (div_lt_iff₀ hTi_pos).mp ht.1
        have ht2 : t * Ti ≤ ((n₀ + d + 1 : ℕ) : ℝ) := (le_div_iff₀ hTi_pos).mp ht.2
        have hceil : ⌈t * Ti⌉₊ = n₀ + 1 + d := by
          have hlo : n₀ + d < ⌈t * Ti⌉₊ := Nat.lt_ceil.mpr ht1
          have hhi : ⌈t * Ti⌉₊ ≤ n₀ + d + 1 := Nat.ceil_le.mpr ht2
          omega
        have htr' : r < t := lt_of_le_of_lt ((le_div_iff₀ hTi_pos).mpr hn₀_ge)
          (lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right n₀ d) hTi_pos.le) ht.1)
        dsimp only [f, c]
        rw [hceil, if_pos ⟨htr', by omega, hTi_pos, hHTi_pos⟩]
      rw [setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by push_cast; linarith) hTi_pos.le)]
      have hlen : (((n₀ + d + 1 : ℕ) : ℝ) / Ti - ((n₀ + d : ℕ) : ℝ) / Ti) = 1 / Ti := by
        push_cast; field_simp [hTi_pos.ne']; ring
      rw [hlen]; ring
    have htail_int : ∫ t in Set.Ioi ((n₀ : ℝ) / Ti), f i t = ∑' d : ℕ, c (n₀ + 1 + d) / Ti := by
      rw [hdecomp_tail, integral_iUnion (fun _ => measurableSet_Ioc) hdisj_tail
        (by rw [← hdecomp_tail]; exact hfi_int.mono_set htail_sub)]
      simp_rw [hint_cell]
    -- Split ∫_{Ioi r} f i = ∫_{Ioc r (n₀/Ti)} f i + ∫_{Ioi (n₀/Ti)} f i
    have hsplit_Ioi : Set.Ioi r = Set.Ioc r ((n₀ : ℝ) / Ti) ∪ Set.Ioi ((n₀ : ℝ) / Ti) :=
      (Set.Ioc_union_Ioi_eq_Ioi ((le_div_iff₀ hTi_pos).mpr hn₀_ge)).symm
    have hint_split : ∫ t in Set.Ioi r, f i t =
        (∫ t in Set.Ioc r ((n₀ : ℝ) / Ti), f i t) + ∑' d : ℕ, c (n₀ + 1 + d) / Ti := by
      have hdisj0 : Disjoint (Set.Ioc r ((n₀ : ℝ) / Ti)) (Set.Ioi ((n₀ : ℝ) / Ti)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [hsplit_Ioi, setIntegral_union hdisj0
        measurableSet_Ioi (hfi_int.mono_set (Set.Ioc_subset_Ioi_self)) (hfi_int.mono_set htail_sub),
        htail_int]
    -- Compute Sband / H(Ti)^m = c(n₀)/Ti + ∑'_{d : ℕ} c(n₀ + 1 + d) / Ti!
    have hSband_eq : Sband μ k m A B (fun n => r * Ti ≤ (n : ℝ)) h (x i) / H F Ti ^ m =
        c n₀ / Ti + ∑' d : ℕ, c (n₀ + 1 + d) / Ti := by
      classical
      have hrange : Set.range (fun d : ℕ => n₀ + d) = {n : ℕ | r * Ti ≤ (n : ℝ)} := by
        ext n; simp only [Set.mem_range, Set.mem_setOf_eq]
        constructor
        · rintro ⟨d, rfl⟩
          exact hn₀_ge.trans (by exact_mod_cast Nat.le_add_right n₀ d)
        · intro hge
          have : n₀ ≤ n := Nat.ceil_le.mpr hge
          exact ⟨n - n₀, by omega⟩
      unfold Sband
      rw [← tsum_div_const]
      have h1 : (∑' n : ℕ, (if r * Ti ≤ (n : ℝ) then
            (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h (x i) else 0) / H F Ti ^ m) =
          ∑' n : ℕ, Set.indicator (Set.range (fun d : ℕ => n₀ + d))
            (fun n => ((H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h (x i)) / H F Ti ^ m) n := by
        congr 1; funext n; rw [hrange]; simp only [Set.indicator_apply, Set.mem_setOf_eq]
        split_ifs <;> simp
      rw [h1, tsum_indicator_range (fun _ _ h => by omega)]
      have hsum_d : Summable (fun d : ℕ => c (n₀ + d) / Ti) := by
        have hsum_int : Summable (fun d : ℕ => ∫ t in Set.Ioc (((n₀ + d : ℕ) : ℝ) / Ti) (((n₀ + d + 1 : ℕ) : ℝ) / Ti), f i t) :=
          (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj_tail
            (by rw [← hdecomp_tail]; exact hfi_int.mono_set htail_sub)).summable
        simp_rw [hint_cell] at hsum_int
        exact (summable_nat_add_iff 1).mp (hsum_int.congr fun d => by congr 2; omega)
      have hcongr_d : (fun d : ℕ => ((H F ((n₀ + d : ℕ) : ℝ) ^ m / ((n₀ + d : ℕ) : ℝ)) *
          critProb μ k (n₀ + d) A B h (x i)) / H F Ti ^ m) = fun d => c (n₀ + d) / Ti := by
        funext d; exact (hc_eq_term (n₀ + d) (by omega)).symm
      rw [hcongr_d, hsum_d.tsum_eq_zero_add, Nat.add_zero]
      congr 1; exact tsum_congr fun d => by congr 2; omega
    -- Bound |c n₀ / Ti - ∫_{Ioc r (n₀/Ti)} f i| ≤ 2 * (3/2) * (r/2)^(-p) * (2/r) / Ti!
    have hcell_0 : ∫ t in Set.Ioc r ((n₀ : ℝ) / Ti), f i t = ((n₀ : ℝ) / Ti - r) * c n₀ := by
      have hconst : Set.EqOn (f i) (fun _ => c n₀) (Set.Ioc r ((n₀ : ℝ) / Ti)) := fun t ht => by
        have ht1 : r * Ti < t * Ti := mul_lt_mul_of_pos_right ht.1 hTi_pos
        have ht2 : t * Ti ≤ (n₀ : ℝ) := (le_div_iff₀ hTi_pos).mp ht.2
        have hceil : ⌈t * Ti⌉₊ = n₀ := by
          have hlo : n₀ - 1 < ⌈t * Ti⌉₊ := by
            apply Nat.lt_ceil.mpr
            have hlt1 : (n₀ : ℝ) - 1 < r * Ti := by linarith
            rw [Nat.cast_sub hn₀_pos, Nat.cast_one]; linarith
          have hhi : ⌈t * Ti⌉₊ ≤ n₀ := Nat.ceil_le.mpr ht2
          omega
        dsimp only [f, c]
        rw [hceil, if_pos ⟨ht.1, hn₀_pos, hTi_pos, hHTi_pos⟩]
      rw [setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le ((le_div_iff₀ hTi_pos).mpr hn₀_ge)]
    have hcn0_nn : 0 ≤ c n₀ := by
      dsimp only [c]
      exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) hHTi_pos.le) m)
        (div_nonneg hTi_pos.le (Nat.cast_nonneg _))) measureReal_nonneg
    have hcn0_le : c n₀ ≤ (3 / 2) * (r / 2) ^ (-p) * (2 / r) := by
      set u₀ : ℝ := (n₀ : ℝ) / Ti
      have hu₀_mem : u₀ ∈ Set.Icc (r / 2) (max (2 * r) 2) := by
        have h1 : u₀ ≤ r + 1 / Ti := by
          dsimp only [u₀]; rw [div_le_iff₀ hTi_pos]; linarith [mul_one_div_cancel hTi_pos.ne']
        have h2 : 1 / Ti ≤ r / 4 := by
          rw [div_le_div_iff₀ hTi_pos (by norm_num : (0 : ℝ) < 4), one_mul]
          have := mul_le_mul_of_nonneg_left hTi_4r hr.le
          rw [mul_div_cancel₀ 4 hr.ne'] at this; linarith
        refine ⟨by linarith [(le_div_iff₀ hTi_pos).mpr hn₀_ge],
          le_trans (by linarith) (le_max_left (2 * r) 2)⟩
      have hbd := (hcomp u₀ hu₀_mem).2
      rw [show u₀ * Ti = (n₀ : ℝ) by dsimp only [u₀]; exact div_mul_cancel₀ _ hTi_pos.ne'] at hbd
      have hH_le : (H F (n₀ : ℝ) / H F Ti) ^ m ≤ (3 / 2) * (r / 2) ^ (-p) := by
        rw [div_pow, div_le_iff₀ hHTim_pos]
        have hup : u₀ ^ (-p) ≤ (r / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu₀_mem.1 (neg_nonpos.mpr hp.le)
        calc H F (n₀ : ℝ) ^ m ≤ (1 + 1 / 2) * u₀ ^ (-p) * H F Ti ^ m := hbd
          _ ≤ (3 / 2) * (r / 2) ^ (-p) * H F Ti ^ m := by
              have h32 : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
              rw [h32]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup (by norm_num)) hHTim_pos.le
      have hTi_n0 : Ti / (n₀ : ℝ) ≤ 2 / r := by
        have hn0_pos' : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
        rw [div_le_div_iff₀ hn0_pos' hr]
        nlinarith only [hn₀_ge, hr, hTi_pos]
      have hcrit1 : critProb μ k n₀ A B h (x i) ≤ 1 := by
        unfold critProb; rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      dsimp only [c]
      calc (H F (n₀ : ℝ) / H F Ti) ^ m * (Ti / (n₀ : ℝ)) * critProb μ k n₀ A B h (x i)
          ≤ ((3 / 2) * (r / 2) ^ (-p)) * (2 / r) * 1 :=
            mul_le_mul (mul_le_mul hH_le hTi_n0 (by positivity) (by positivity)) hcrit1 measureReal_nonneg (by positivity)
        _ = (3 / 2) * (r / 2) ^ (-p) * (2 / r) := mul_one _
    rw [hSband_eq, hint_split, hcell_0, add_sub_add_right_eq_sub]
    have hdiff_le : |c n₀ / Ti - ((n₀ : ℝ) / Ti - r) * c n₀| ≤ 2 * c n₀ / Ti := by
      have hwidth_nn : 0 ≤ (n₀ : ℝ) / Ti - r := sub_nonneg.mpr ((le_div_iff₀ hTi_pos).mpr hn₀_ge)
      have hwidth_le : (n₀ : ℝ) / Ti - r ≤ 1 / Ti := by
        rw [sub_le_iff_le_add, div_le_iff₀ hTi_pos, add_mul, one_div_mul_cancel hTi_pos.ne']
        linarith
      have h1 : 0 ≤ c n₀ / Ti := div_nonneg hcn0_nn hTi_pos.le
      have h2 : 0 ≤ ((n₀ : ℝ) / Ti - r) * c n₀ := mul_nonneg hwidth_nn hcn0_nn
      have h3 : ((n₀ : ℝ) / Ti - r) * c n₀ ≤ c n₀ / Ti := by
        calc ((n₀ : ℝ) / Ti - r) * c n₀ ≤ (1 / Ti) * c n₀ := mul_le_mul_of_nonneg_right hwidth_le hcn0_nn
          _ = c n₀ / Ti := by ring
      have h4 : 2 * c n₀ / Ti = 2 * (c n₀ / Ti) := mul_div_assoc 2 (c n₀) Ti
      rw [abs_le]; exact ⟨by linarith [h1, h2, h3, h4], by linarith [h1, h2, h3, h4]⟩
    exact hdiff_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcn0_le (by norm_num)) hTi_pos.le)
  -- Contradict hx_bad using hDCT and hint_diff!
  have hlim_ratio : Tendsto (fun i =>
      Sband μ k m A B (fun n => r * Tfn (x i) ≤ (n : ℝ)) h (x i) / H F (Tfn (x i)) ^ m)
      atTop (𝓝 (K_int ν α k p h r)) := by
    have h1 := (tendsto_zero_iff_abs_tendsto_zero _).mpr hint_diff
    simpa using h1.add hDCT
  obtain ⟨i, hi⟩ := (hlim_ratio.eventually (Metric.ball_mem_nhds (K_int ν α k p h r) hε)).exists
  exact not_lt_of_ge (hx_bad i) hi

end CriticalAgeLimit

/-! ## Section 4: Intermediate band upper bounds and transition (`p = 1`) asymptotics

Matches `paper/summation.tex`, Subsections 4.2 and 4.3 (`\eqref{eq:bandbound}` and the
`p = 1` band evaluation via `CriticalQueueBand.critical_band_uniform`). -/

private lemma Sband_eq_finset_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k m : ℕ} {A B : ℤ → Ω → ℝ} {P : ℕ → Prop} [DecidablePred P] {h x : ℝ}
    {S : Finset ℕ} (hS : ∀ n : ℕ, P n → n ∈ S) :
    Sband μ k m A B P h x =
      ∑ n ∈ S, if P n then (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0 := by
  unfold Sband
  have heq : (fun n : ℕ => @ite ℝ (P n) (Classical.propDecidable (P n))
        ((H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x) 0) =
      fun n : ℕ => if P n then (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0 := by
    funext n; by_cases hp : P n <;> simp [hp]
  rw [heq]
  exact tsum_eq_sum fun n hn => if_neg fun hp => hn (hS n hp)

section BandBounds

/-- Helper: `H F x → 0` as `x → ∞` for any regularly varying tail with `α > 1`. -/
private lemma H_tendsto_zero_of_regularServiceTail {α : ℝ} {F : ℝ → ℝ}
    (hα : 1 < α) (hanti : Antitone F) (hF : RegularServiceTail α F) :
    Tendsto (fun x => H F x) atTop (𝓝 0) := by
  set ζ : ℝ := (α - 1) / 2
  have hζ : 0 < ζ := by positivity
  obtain ⟨y₀, hy₀_pos, _, _, C_hi, hC_hi_pos, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  have hFy0_nn : 0 ≤ F y₀ := by
    obtain ⟨x₀, hx₀⟩ := (regularServiceTail_pos hF).exists
    by_cases hle : y₀ ≤ x₀
    · exact le_trans hx₀.le (hanti hle)
    · have h1 := (regularServiceTail_pos hF).and (eventually_ge_atTop y₀)
      obtain ⟨x₁, hx₁_pos, hx₁_ge⟩ := h1.exists
      exact le_trans hx₁_pos.le (hanti hx₁_ge)
  have hpow0 : Tendsto (fun x : ℝ => (C_hi * y₀ ^ (α - ζ) * F y₀) * x ^ (-((α - 1) / 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0 < (α - 1) / 2)).const_mul
      (C_hi * y₀ ^ (α - ζ) * F y₀)
  refine squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
    exact mul_nonneg hx.le hFx.le) ?_ hpow0
  filter_upwards [eventually_ge_atTop y₀, regularServiceTail_pos hF] with x hx hFx
  have hx_pos : 0 < x := lt_of_lt_of_le hy₀_pos hx
  have hFy0_pos : 0 < F y₀ := lt_of_lt_of_le hFx (hanti hx)
  have hpot_x := (hpot y₀ le_rfl (x / y₀) ((one_le_div hy₀_pos).mpr hx)).2
  rw [div_mul_cancel₀ _ hy₀_pos.ne', div_le_iff₀ hFy0_pos] at hpot_x
  unfold H
  have h1 : x * ((x / y₀) ^ (-α + ζ)) = y₀ ^ (α - ζ) * x ^ (-((α - 1) / 2)) := by
    rw [Real.div_rpow hx_pos.le hy₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy₀_pos.le,
      show -(-α + ζ) = α - ζ by ring]
    calc x * (x ^ (-α + ζ) * y₀ ^ (α - ζ))
        = y₀ ^ (α - ζ) * (x ^ (-α + ζ) * x) := by ring
      _ = y₀ ^ (α - ζ) * x ^ (-α + ζ + 1) := by rw [← Real.rpow_add_one hx_pos.ne']
      _ = y₀ ^ (α - ζ) * x ^ (-((α - 1) / 2)) := by congr 2; dsimp only [ζ]; ring
  calc x * F x ≤ x * (C_hi * (x / y₀) ^ (-α + ζ) * F y₀) := mul_le_mul_of_nonneg_left hpot_x hx_pos.le
    _ = C_hi * (x * (x / y₀) ^ (-α + ζ)) * F y₀ := by ring
    _ = (C_hi * y₀ ^ (α - ζ) * F y₀) * x ^ (-((α - 1) / 2)) := by rw [h1]; ring

/-- Universal second-term bound for `Sband`: for any `p = m * (α - 1) > 0`, with `q = p + 3`,
    `∑_{L x < n < r T} (H(n)^m / n) * (n / T)^q ≤ C * H(T)^m * r` eventually for all `L ≥ 1`, `0 < r ≤ 1`. -/
lemma sum_H_pow_div_n_mul_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let p := (m : ℝ) * (α - 1)
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ᶠ x in atTop,
        (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) ≤
          C * H F (Tfn x) ^ m * r := by
  intro F Tfn p
  set β : ℝ := α - 1
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < p := mul_pos hm_pos hβ
  have hanti : Antitone F := tail_antitone μ (B 0)
  have hF_nn : ∀ u, 0 ≤ F u := fun u => tail_nonneg μ (B 0) u
  set ζ : ℝ := min (1 / (2 * (m : ℝ))) (β / 2)
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hmζ_le : (m : ℝ) * ζ ≤ 1 / 2 := by
    have h1 : ζ ≤ 1 / (2 * (m : ℝ)) := min_le_left _ _
    calc (m : ℝ) * ζ ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left h1 hm_pos.le
      _ = 1 / 2 := by field_simp [hm_pos.ne']
  obtain ⟨y₀, hy₀_pos, C_lo, hC_lo_pos, _, _, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  refine ⟨(C_lo⁻¹) ^ m, pow_pos (inv_pos.mpr hC_lo_pos) m, fun L hL r hr hr1 => ?_⟩
  filter_upwards [eventually_ge_atTop (max y₀ 1),
    hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hT_atTop.eventually (regularServiceTail_pos hF)] with x hx_ge hTx_pos hFTx_pos
  have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) hx_ge
  have hx_1 : 1 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hTx_ne : Tfn x ≠ 0 := hTx_pos.ne'
  have hHT_pos : 0 < H F (Tfn x) := mul_pos hTx_pos hFTx_pos
  set N_hi : ℕ := ⌊r * Tfn x⌋₊
  have hfin : (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) =
      ∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0 := by
    refine tsum_eq_sum fun n hn => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩
    apply hn; rw [Finset.mem_Icc]
    have hLx1 : 1 ≤ L * x := one_le_mul_of_one_le_of_one_le hL hx_1
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith)
    have hnN : n ≤ N_hi := Nat.le_floor h2.le
    exact ⟨hn1, hnN⟩
  rw [hfin]
  have hterm : ∀ n ∈ Finset.Icc 1 N_hi,
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) ≤
      (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (1 / Tfn x) * r := fun n _ => by
    split_ifs with hcond
    · rcases hcond with ⟨hn_gt, hn_lt⟩
      have hn_y0 : y₀ ≤ (n : ℝ) := le_trans hx_y0 (le_trans (le_mul_of_one_le_left (by linarith) hL) hn_gt.le)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hy₀_pos hn_y0
      have hn_le_T : (n : ℝ) ≤ Tfn x := hn_lt.le.trans (mul_le_of_le_one_left hTx_pos.le hr1)
      have ht_ge1 : 1 ≤ Tfn x / (n : ℝ) := (one_le_div hn_pos).mpr hn_le_T
      have hFn_pos : 0 < F (n : ℝ) := lt_of_lt_of_le hFTx_pos (hanti hn_le_T)
      have hpot_n := (hpot (n : ℝ) hn_y0 (Tfn x / (n : ℝ)) ht_ge1).1
      rw [div_mul_cancel₀ _ hn_pos.ne', le_div_iff₀ hFn_pos] at hpot_n
      have hFn_le : F (n : ℝ) ≤ C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-α - ζ) * F (Tfn x) := by
        have h1 : ((n : ℝ) / Tfn x) ^ (-α - ζ) = ((Tfn x / (n : ℝ)) ^ (-α - ζ))⁻¹ := by
          rw [← Real.inv_rpow (div_nonneg hTx_pos.le hn_pos.le), inv_div]
        rw [h1, ← mul_inv, mul_comm _ (F (Tfn x)), ← div_eq_mul_inv,
          le_div_iff₀ (mul_pos hC_lo_pos (Real.rpow_pos_of_pos (div_pos hTx_pos hn_pos) _))]
        linarith
      have hH_le : H F (n : ℝ) ≤ C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-β - ζ) * H F (Tfn x) := by
        unfold H
        have hpow1 : ((n : ℝ) / Tfn x) * ((n : ℝ) / Tfn x) ^ (-α - ζ) = ((n : ℝ) / Tfn x) ^ (-β - ζ) := by
          rw [← Real.rpow_one_add' (div_nonneg hn_pos.le hTx_pos.le) (by linarith [hβ, hζ])]
          congr 1; dsimp only [β]; ring
        calc (n : ℝ) * F (n : ℝ)
            ≤ (n : ℝ) * (C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-α - ζ) * F (Tfn x)) :=
              mul_le_mul_of_nonneg_left hFn_le hn_pos.le
          _ = C_lo⁻¹ * (((n : ℝ) / Tfn x) * ((n : ℝ) / Tfn x) ^ (-α - ζ)) * (Tfn x * F (Tfn x)) := by
              field_simp [hTx_ne]
          _ = C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-β - ζ) * (Tfn x * F (Tfn x)) := by rw [hpow1]
      have hHm_le : H F (n : ℝ) ^ m ≤ (C_lo⁻¹) ^ m * ((n : ℝ) / Tfn x) ^ (-p - (m : ℝ) * ζ) * H F (Tfn x) ^ m := by
        have h1 := pow_le_pow_left₀ (mul_nonneg hn_pos.le hFn_pos.le) hH_le m
        conv_rhs at h1 =>
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) / Tfn x) ^ (-β - ζ)) m,
            ← Real.rpow_mul (div_nonneg hn_pos.le hTx_pos.le)]
        exact h1.trans_eq (by congr 3; dsimp only [p]; ring)
      have hdiv_n : (1 / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) =
          (1 / Tfn x) * ((n : ℝ) / Tfn x) ^ (p + 2) := by
        have h1 : ((n : ℝ) / Tfn x) ^ (p + 3) = ((n : ℝ) / Tfn x) * ((n : ℝ) / Tfn x) ^ (p + 2) := by
          rw [← Real.rpow_one_add' (div_nonneg hn_pos.le hTx_pos.le) (by linarith [hp])]; congr 1; ring
        rw [h1]; field_simp [hn_pos.ne', hTx_pos.ne']
      have hpow_comb : ((n : ℝ) / Tfn x) ^ (-p - (m : ℝ) * ζ) * ((n : ℝ) / Tfn x) ^ (p + 2) =
          ((n : ℝ) / Tfn x) ^ (2 - (m : ℝ) * ζ) := by
        rw [← Real.rpow_add (div_pos hn_pos hTx_pos)]; congr 1; ring
      have hnT_le_r : (n : ℝ) / Tfn x ≤ r := (div_le_iff₀ hTx_pos).mpr hn_lt.le
      have hpow_r : ((n : ℝ) / Tfn x) ^ (2 - (m : ℝ) * ζ) ≤ r := by
        have h1 : ((n : ℝ) / Tfn x) ^ (2 - (m : ℝ) * ζ) ≤ r ^ (2 - (m : ℝ) * ζ) :=
          Real.rpow_le_rpow (div_nonneg hn_pos.le hTx_pos.le) hnT_le_r (by linarith)
        have h2 : r ^ (2 - (m : ℝ) * ζ) ≤ r ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
        rw [Real.rpow_one] at h2
        exact h1.trans h2
      calc (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3)
          = H F (n : ℝ) ^ m * ((1 / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3)) := by ring
        _ = H F (n : ℝ) ^ m * ((1 / Tfn x) * ((n : ℝ) / Tfn x) ^ (p + 2)) := by rw [hdiv_n]
        _ ≤ ((C_lo⁻¹) ^ m * ((n : ℝ) / Tfn x) ^ (-p - (m : ℝ) * ζ) * H F (Tfn x) ^ m) *
              ((1 / Tfn x) * ((n : ℝ) / Tfn x) ^ (p + 2)) :=
            mul_le_mul_of_nonneg_right hHm_le (by positivity)
        _ = (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (1 / Tfn x) *
              (((n : ℝ) / Tfn x) ^ (-p - (m : ℝ) * ζ) * ((n : ℝ) / Tfn x) ^ (p + 2)) := by ring
        _ = (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (1 / Tfn x) * ((n : ℝ) / Tfn x) ^ (2 - (m : ℝ) * ζ) := by rw [hpow_comb]
        _ ≤ (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (1 / Tfn x) * r :=
            mul_le_mul_of_nonneg_left hpow_r (by positivity)
    · positivity
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard : ((Finset.Icc 1 N_hi).card : ℝ) ≤ r * Tfn x := by
    rw [Nat.card_Icc]
    have hle : N_hi + 1 - 1 = N_hi := by omega
    rw [hle]
    exact Nat.floor_le (mul_nonneg hr.le hTx_pos.le)
  calc (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0)
      ≤ ((Finset.Icc 1 N_hi).card : ℝ) * ((C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (1 / Tfn x) * r) := hsum_le
    _ ≤ (r * Tfn x) * ((C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (1 / Tfn x) * r) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * (r * r) := by field_simp [hTx_ne]
    _ ≤ (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * r :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le hr1) (by positivity)

/-- Intermediate band upper bound for `p = m * (α - 1) < 1` (`paper/summation.tex`, `\eqref{eq:bandbound}`):
    `Sband (L x < n < r T) h x ≤ C * H(T)^m * r ^ ((1 - p) / 2)` eventually for all `L ≥ 1`, `0 < r ≤ 1`. -/
theorem band_sum_upper_p_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α h : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α) (hh : 0 < h)
    (hp_lt1 : (m : ℝ) * (α - 1) < 1)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let p := (m : ℝ) * (α - 1)
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ᶠ x in atTop,
        Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x ≤
          C * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by
  intro F Tfn p
  set β : ℝ := α - 1
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < p := mul_pos hm_pos hβ
  have hanti : Antitone F := tail_antitone μ (B 0)
  obtain ⟨C_q, hC_q_pos, hev_q⟩ := critical_power_bound hk hα hh (by linarith : 0 < p + 3) hQ hF hlight
  obtain ⟨C_2, hC_2_pos, hev_2⟩ := sum_H_pow_div_n_mul_pow_le hk hm hα hQ hF hlight
  set ζ : ℝ := (1 - p) / (2 * (m : ℝ))
  have hζ : 0 < ζ := by positivity
  set a : ℝ := (1 + p) / 2
  have ha_lt1 : a < 1 := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have h1ma : 1 - a = (1 - p) / 2 := by dsimp only [a]; ring
  have h1ma_pos : 0 < 1 - a := by linarith [ha_lt1]
  obtain ⟨y₀, hy₀_pos, C_lo, hC_lo_pos, _, _, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  have hTF := critTime_mul_F_eventually_le_one hk hα hQ hF hlight
  set C : ℝ := C_q * ((C_lo⁻¹) ^ m / (1 - a)) + C_q * C_2
  refine ⟨C, by positivity, fun L hL r hr hr1 => ?_⟩
  filter_upwards [hev_q, hev_2 L hL r hr hr1, hTF, eventually_ge_atTop (max y₀ 1),
    hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hT_atTop.eventually (regularServiceTail_pos hF),
    regularServiceTail_pos hF] with x hq_x h2_x hTF_x hx_ge hTx_pos hFTx_pos hFx_pos
  have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) hx_ge
  have hx_1 : 1 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hTx_ne : Tfn x ≠ 0 := hTx_pos.ne'
  set N_hi : ℕ := ⌊r * Tfn x⌋₊
  have hfin_eq : ∀ g : ℕ → ℝ,
      (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then g n else 0) =
      ∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then g n else 0 := fun g => by
    refine tsum_eq_sum fun n hn => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩
    apply hn; rw [Finset.mem_Icc]
    have hLx1 : 1 ≤ L * x := one_le_mul_of_one_le_of_one_le hL hx_1
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith), Nat.le_floor h2.le⟩
  rw [Sband_eq_finset_sum (S := Finset.Icc 1 N_hi) (fun n ⟨h1, h2⟩ => Finset.mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith [one_le_mul_of_one_le_of_one_le hL hx_1]),
      Nat.le_floor h2.le⟩)]
  -- Pointwise split via critical_power_bound
  have hpt : ∀ n ∈ Finset.Icc 1 N_hi,
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then C_q * F x * H F (n : ℝ) ^ m else 0) +
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        C_q * ((H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3)) else 0) := fun n hn => by
    split_ifs with hcond
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn_le_T : (n : ℝ) ≤ Tfn x := hcond.2.le.trans (mul_le_of_le_one_left hTx_pos.le hr1)
      have hcp := hq_x n hn1 hn_le_T
      have hHm_nn : 0 ≤ H F (n : ℝ) ^ m := pow_nonneg (mul_nonneg hn_pos.le (tail_nonneg μ (B 0) _)) m
      calc (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x
          ≤ (H F (n : ℝ) ^ m / (n : ℝ)) * (C_q * (n : ℝ) * F x + C_q * ((n : ℝ) / Tfn x) ^ (p + 3)) :=
            mul_le_mul_of_nonneg_left hcp (div_nonneg hHm_nn hn_pos.le)
        _ = C_q * F x * H F (n : ℝ) ^ m +
            C_q * ((H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3)) := by field_simp [hn_pos.ne']
    · simp
  have hsum_split : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
      C_q * F x * (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) +
      C_q * (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    gcongr with n _
    · split_ifs <;> simp
    · split_ifs <;> simp
  -- Bound second sum using h2_x and r ≤ r^((1 - p) / 2)
  have hr_le : r ≤ r ^ ((1 - p) / 2) := by
    have h1 : r ^ (1 : ℝ) ≤ r ^ ((1 - p) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    simpa [Real.rpow_one] using h1
  have hsum2_le : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) ≤
      C_2 * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by
    rw [← hfin_eq]
    exact h2_x.trans (mul_le_mul_of_nonneg_left hr_le
      (mul_nonneg hC_2_pos.le (pow_nonneg (mul_nonneg hTx_pos.le hFTx_pos.le) m)))
  -- Bound first sum via Potter + integral comparison ∫_0^r u^(-a) du = r^(1 - a) / (1 - a)
  have hsum1_le : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) ≤
      ((C_lo⁻¹) ^ m / (1 - a)) * Tfn x * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by
    have hpt1 : ∀ n ∈ Finset.Icc 1 N_hi,
        (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) ≤
        (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m *
          (∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a)) := fun n hn => by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hle_end : ((n - 1 : ℕ) : ℝ) / Tfn x ≤ (n : ℝ) / Tfn x :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hTx_pos.le
      have hint_nn : 0 ≤ ∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a) :=
        intervalIntegral.integral_nonneg hle_end (fun u hu => Real.rpow_nonneg
          (le_trans (div_nonneg (Nat.cast_nonneg _) hTx_pos.le) hu.1) _)
      split_ifs with hcond
      · rcases hcond with ⟨hn_gt, hn_lt⟩
        have hn_y0 : y₀ ≤ (n : ℝ) := le_trans hx_y0 (le_trans (le_mul_of_one_le_left (by linarith) hL) hn_gt.le)
        have hn_le_T : (n : ℝ) ≤ Tfn x := hn_lt.le.trans (mul_le_of_le_one_left hTx_pos.le hr1)
        have ht_ge1 : 1 ≤ Tfn x / (n : ℝ) := (one_le_div hn_pos).mpr hn_le_T
        have hFn_pos : 0 < F (n : ℝ) := lt_of_lt_of_le hFTx_pos (hanti hn_le_T)
        have hpot_n := (hpot (n : ℝ) hn_y0 (Tfn x / (n : ℝ)) ht_ge1).1
        rw [div_mul_cancel₀ _ hn_pos.ne', le_div_iff₀ hFn_pos] at hpot_n
        have hFn_le : F (n : ℝ) ≤ C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-α - ζ) * F (Tfn x) := by
          have h1 : ((n : ℝ) / Tfn x) ^ (-α - ζ) = ((Tfn x / (n : ℝ)) ^ (-α - ζ))⁻¹ := by
            rw [← Real.inv_rpow (div_nonneg hTx_pos.le hn_pos.le), inv_div]
          rw [h1, ← mul_inv, mul_comm _ (F (Tfn x)), ← div_eq_mul_inv,
            le_div_iff₀ (mul_pos hC_lo_pos (Real.rpow_pos_of_pos (div_pos hTx_pos hn_pos) _))]
          linarith
        have hH_le : H F (n : ℝ) ≤ C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-β - ζ) * H F (Tfn x) := by
          unfold H
          have hpow1 : ((n : ℝ) / Tfn x) * ((n : ℝ) / Tfn x) ^ (-α - ζ) = ((n : ℝ) / Tfn x) ^ (-β - ζ) := by
            rw [← Real.rpow_one_add' (div_nonneg hn_pos.le hTx_pos.le) (by linarith [hβ, hζ])]
            congr 1; ring
          calc (n : ℝ) * F (n : ℝ)
              ≤ (n : ℝ) * (C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-α - ζ) * F (Tfn x)) :=
                mul_le_mul_of_nonneg_left hFn_le hn_pos.le
            _ = C_lo⁻¹ * (((n : ℝ) / Tfn x) * ((n : ℝ) / Tfn x) ^ (-α - ζ)) * (Tfn x * F (Tfn x)) := by
                field_simp [hTx_ne]
            _ = C_lo⁻¹ * ((n : ℝ) / Tfn x) ^ (-β - ζ) * (Tfn x * F (Tfn x)) := by rw [hpow1]
        have hHm_le : H F (n : ℝ) ^ m ≤ (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * ((n : ℝ) / Tfn x) ^ (-a) := by
          have h1 := pow_le_pow_left₀ (mul_nonneg hn_pos.le hFn_pos.le) hH_le m
          conv_rhs at h1 =>
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) / Tfn x) ^ (-β - ζ)) m,
              ← Real.rpow_mul (div_nonneg hn_pos.le hTx_pos.le)]
          have hexp : (-β - ζ) * (m : ℝ) = -a := by
            change (-(α - 1) - (1 - (m : ℝ) * (α - 1)) / (2 * (m : ℝ))) * (m : ℝ) = -((1 + (m : ℝ) * (α - 1)) / 2)
            field_simp [hm_pos.ne']; ring
          rw [hexp] at h1
          exact h1.trans_eq (by ring)
        -- Compare ((n / T)^(-a)) * (1 / T) ≤ ∫_{((n-1)/T)}^{(n/T)} u^(-a) du
        have hcell : ((n : ℝ) / Tfn x) ^ (-a) / Tfn x ≤
            ∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a) := by
          have hint_rpow : IntervalIntegrable (fun u : ℝ => u ^ (-a)) volume
              (((n - 1 : ℕ) : ℝ) / Tfn x) ((n : ℝ) / Tfn x) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith [ha_lt1])
          have hconst_int : ∫ _u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), ((n : ℝ) / Tfn x) ^ (-a) =
              ((n : ℝ) / Tfn x) ^ (-a) / Tfn x := by
            rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
            field_simp [hTx_pos.ne']; ring
          rw [← hconst_int]
          refine intervalIntegral.integral_mono_ae_restrict hle_end intervalIntegrable_const hint_rpow ?_
          have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
            rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0] with u hu hu0
          have hu_pos : 0 < u := lt_of_le_of_ne (le_trans (div_nonneg (Nat.cast_nonneg _) hTx_pos.le) hu.1) (Ne.symm hu0)
          exact Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (by linarith [ha_pos])
        have hcoef_nn : 0 ≤ (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m :=
          mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_lo_pos.le) m) hTx_pos.le)
            (pow_nonneg (mul_nonneg hTx_pos.le hFTx_pos.le) m)
        calc H F (n : ℝ) ^ m ≤ (C_lo⁻¹) ^ m * H F (Tfn x) ^ m * ((n : ℝ) / Tfn x) ^ (-a) := hHm_le
          _ = (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m * (((n : ℝ) / Tfn x) ^ (-a) / Tfn x) := by
              field_simp [hTx_ne]
          _ ≤ (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m *
                (∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a)) :=
              mul_le_mul_of_nonneg_left hcell hcoef_nn
      · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_lo_pos.le) m) hTx_pos.le)
          (pow_nonneg (mul_nonneg hTx_pos.le hFTx_pos.le) m)) hint_nn
    have hsum_cells : (∑ n ∈ Finset.Icc 1 N_hi, ∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a)) =
        ∫ u in (0 : ℝ)..((N_hi : ℝ) / Tfn x), u ^ (-a) := by
      have hshift : (∑ n ∈ Finset.Icc 1 N_hi, ∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a)) =
          ∑ j ∈ Finset.range N_hi, ∫ u in ((j : ℝ) / Tfn x)..(((j + 1 : ℕ) : ℝ) / Tfn x), u ^ (-a) := by
        refine Finset.sum_bij (fun n _ => n - 1) (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ h => ?_)
          (fun j hj => ⟨j + 1, ?_, by omega⟩) (fun n hn => ?_)
        · rw [Finset.mem_range]; rw [Finset.mem_Icc] at hn; omega
        · rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hn; congr 3; omega
      rw [hshift, intervalIntegral.sum_integral_adjacent_intervals
        (fun j _ => intervalIntegral.intervalIntegrable_rpow' (by linarith [ha_lt1]))]
      simp
    have hint_le : ∫ u in (0 : ℝ)..((N_hi : ℝ) / Tfn x), u ^ (-a) ≤ r ^ ((1 - p) / 2) / (1 - a) := by
      have hN_le_r : (N_hi : ℝ) / Tfn x ≤ r :=
        (div_le_iff₀ hTx_pos).mpr (Nat.floor_le (mul_nonneg hr.le hTx_pos.le))
      have h1 : ∫ u in (0 : ℝ)..((N_hi : ℝ) / Tfn x), u ^ (-a) ≤ ∫ u in (0 : ℝ)..r, u ^ (-a) := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegral.intervalIntegrable_rpow' (r := -a) (a := (0 : ℝ)) (b := (N_hi : ℝ) / Tfn x) (by linarith [ha_lt1]))
          (intervalIntegral.intervalIntegrable_rpow' (r := -a) (a := (N_hi : ℝ) / Tfn x) (b := r) (by linarith [ha_lt1]))
        have hnn : 0 ≤ ∫ u in ((N_hi : ℝ) / Tfn x)..r, u ^ (-a) :=
          intervalIntegral.integral_nonneg hN_le_r (fun u hu => Real.rpow_nonneg
            (le_trans (div_nonneg (Nat.cast_nonneg _) hTx_pos.le) hu.1) _)
        linarith
      conv_rhs at h1 =>
        rw [integral_rpow (Or.inl (by linarith [ha_lt1])), Real.zero_rpow (by linarith [ha_lt1]), sub_zero]
      have h2 : -a + 1 = 1 - a := by ring
      rw [h2] at h1
      simpa only [← h1ma] using h1
    have hcoef_nn : 0 ≤ (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m :=
      mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_lo_pos.le) m) hTx_pos.le)
        (pow_nonneg (mul_nonneg hTx_pos.le hFTx_pos.le) m)
    calc (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0)
        ≤ ∑ n ∈ Finset.Icc 1 N_hi, (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m *
            (∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a)) := Finset.sum_le_sum hpt1
      _ = (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m *
            (∑ n ∈ Finset.Icc 1 N_hi, ∫ u in (((n - 1 : ℕ) : ℝ) / Tfn x)..((n : ℝ) / Tfn x), u ^ (-a)) := by
            rw [Finset.mul_sum]
      _ = (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m * (∫ u in (0 : ℝ)..((N_hi : ℝ) / Tfn x), u ^ (-a)) := by
            rw [hsum_cells]
      _ ≤ (C_lo⁻¹) ^ m * Tfn x * H F (Tfn x) ^ m * (r ^ ((1 - p) / 2) / (1 - a)) :=
            mul_le_mul_of_nonneg_left hint_le hcoef_nn
      _ = ((C_lo⁻¹) ^ m / (1 - a)) * Tfn x * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by ring
  calc (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0)
      ≤ C_q * F x * (((C_lo⁻¹) ^ m / (1 - a)) * Tfn x * H F (Tfn x) ^ m * r ^ ((1 - p) / 2)) +
          C_q * (C_2 * H F (Tfn x) ^ m * r ^ ((1 - p) / 2)) :=
        hsum_split.trans (add_le_add (mul_le_mul_of_nonneg_left hsum1_le (by positivity))
          (mul_le_mul_of_nonneg_left hsum2_le hC_q_pos.le))
    _ = C_q * ((C_lo⁻¹) ^ m / (1 - a)) * (Tfn x * F x) * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) +
          C_q * C_2 * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by ring
    _ ≤ C_q * ((C_lo⁻¹) ^ m / (1 - a)) * 1 * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) +
          C_q * C_2 * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by
        have hcoef1 : 0 ≤ C_q * ((C_lo⁻¹) ^ m / (1 - a)) := by positivity
        have hHTm_nn : 0 ≤ H F (Tfn x) ^ m * r ^ ((1 - p) / 2) :=
          mul_nonneg (pow_nonneg (mul_nonneg hTx_pos.le hFTx_pos.le) m) (Real.rpow_nonneg hr.le _)
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTF_x hcoef1) hHTm_nn
        linarith
    _ = C * H F (Tfn x) ^ m * r ^ ((1 - p) / 2) := by dsimp only [C]; ring

/-- Tail sum of `H(n)^m` for `p = m * (α - 1) > 1`:
    `∑_{n > L x} H(n)^m ≤ C * L * x * H(L x)^m` eventually, uniformly in `L ≥ 1`. -/
lemma sum_H_pow_tail_p_gt_one {α : ℝ} {F : ℝ → ℝ} {m : ℕ}
    (hm : 0 < m) (hα : 1 < α) (hp_gt1 : 1 < (m : ℝ) * (α - 1))
    (hanti : Antitone F) (hF : RegularServiceTail α F) :
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L →
      ∀ᶠ x in atTop,
        Summable (fun n : ℕ => if L * x < (n : ℝ) then H F (n : ℝ) ^ m else 0) ∧
        (∑' n : ℕ, if L * x < (n : ℝ) then H F (n : ℝ) ^ m else 0) ≤
          C * L * x * H F (L * x) ^ m := by
  set p : ℝ := (m : ℝ) * (α - 1)
  set β : ℝ := α - 1
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set ζ : ℝ := (p - 1) / (2 * (m : ℝ))
  have hζ : 0 < ζ := by positivity
  set a : ℝ := (p + 1) / 2
  have ha_gt1 : 1 < a := by dsimp only [a]; linarith
  obtain ⟨y₀, hy₀_pos, _, _, C_hi, hC_hi_pos, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  set C : ℝ := C_hi ^ m * (1 + 1 / (a - 1))
  refine ⟨C, by positivity, fun L hL => ?_⟩
  filter_upwards [eventually_ge_atTop (max y₀ 1),
    (Tendsto.const_mul_atTop (by linarith : 0 < L) tendsto_id).eventually (regularServiceTail_pos hF)]
    with x hx_ge hFLx_pos
  have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) hx_ge
  have hx_1 : 1 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hLx_ge1 : 1 ≤ L * x := one_le_mul_of_one_le_of_one_le hL hx_1
  have hLx_y0 : y₀ ≤ L * x := le_trans hx_y0 (le_mul_of_one_le_left (by linarith) hL)
  have hLx_pos : 0 < L * x := lt_of_lt_of_le one_pos hLx_ge1
  have hFLx_pos' : 0 < F (L * x) := by simpa using hFLx_pos
  have hHLx_pos : 0 < H F (L * x) := mul_pos hLx_pos hFLx_pos'
  have hF_nn : ∀ u, 0 ≤ F u := fun u => by
    obtain ⟨u₁, hu₁_pos, hu₁_ge⟩ := ((regularServiceTail_pos hF).and (eventually_ge_atTop u)).exists
    exact le_trans hu₁_pos.le (hanti hu₁_ge)
  set n₀ : ℕ := ⌊L * x⌋₊ + 1
  have hn₀_gt : L * x < (n₀ : ℝ) := by
    dsimp only [n₀]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (L * x)
  -- Pointwise Potter bound for all n > L * x
  have hpt : ∀ n : ℕ, L * x < (n : ℝ) →
      H F (n : ℝ) ^ m ≤ C_hi ^ m * H F (L * x) ^ m * ((n : ℝ) / (L * x)) ^ (-a) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hLx_pos hn
    have ht_ge1 : 1 ≤ (n : ℝ) / (L * x) := (one_le_div hLx_pos).mpr hn.le
    have hpot_n := (hpot (L * x) hLx_y0 ((n : ℝ) / (L * x)) ht_ge1).2
    rw [div_mul_cancel₀ _ hLx_pos.ne', div_le_iff₀ hFLx_pos'] at hpot_n
    have hH_le : H F (n : ℝ) ≤ C_hi * ((n : ℝ) / (L * x)) ^ (-β + ζ) * H F (L * x) := by
      unfold H
      have hζ_lt_β : ζ < β := by
        change (p - 1) / (2 * (m : ℝ)) < β
        rw [div_lt_iff₀ (by positivity)]
        have hp_eq : p = (m : ℝ) * β := rfl
        nlinarith [hβ, hm_pos]
      have hpow1 : ((n : ℝ) / (L * x)) * ((n : ℝ) / (L * x)) ^ (-α + ζ) =
          ((n : ℝ) / (L * x)) ^ (-β + ζ) := by
        rw [← Real.rpow_one_add' (div_nonneg hn_pos.le hLx_pos.le) (by
          have hβ_eq : β = α - 1 := rfl; linarith)]
        congr 1; ring
      calc (n : ℝ) * F (n : ℝ)
          ≤ (n : ℝ) * (C_hi * ((n : ℝ) / (L * x)) ^ (-α + ζ) * F (L * x)) :=
            mul_le_mul_of_nonneg_left hpot_n hn_pos.le
        _ = C_hi * (((n : ℝ) / (L * x)) * ((n : ℝ) / (L * x)) ^ (-α + ζ)) * (L * x * F (L * x)) := by
            field_simp [hLx_pos.ne']
        _ = C_hi * ((n : ℝ) / (L * x)) ^ (-β + ζ) * (L * x * F (L * x)) := by rw [hpow1]
    have h1 := pow_le_pow_left₀ (mul_nonneg hn_pos.le (hF_nn _)) hH_le m
    conv_rhs at h1 =>
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) / (L * x)) ^ (-β + ζ)) m,
        ← Real.rpow_mul (div_nonneg hn_pos.le hLx_pos.le)]
    have hexp : (-β + ζ) * (m : ℝ) = -a := by
      change (-(α - 1) + ((m : ℝ) * (α - 1) - 1) / (2 * (m : ℝ))) * (m : ℝ) = -(((m : ℝ) * (α - 1) + 1) / 2)
      field_simp [hm_pos.ne']; ring
    rw [hexp] at h1
    exact h1.trans_eq (by ring)
  -- Summability and sum bound for ((n : ℝ) / (L * x)) ^ (-a) over n > L * x
  have hsum_rpow : Summable (fun n : ℕ => if L * x < (n : ℝ) then ((n : ℝ) / (L * x)) ^ (-a) else 0) := by
    have hbase : Summable (fun n : ℕ => (L * x) ^ a * ((n : ℝ) ^ (-a))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left ((L * x) ^ a)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hbase
    split_ifs with hn
    · rw [Real.div_rpow (Nat.cast_nonneg n) hLx_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hLx_pos.le, neg_neg, mul_comm]
    · positivity
  have hsum_H : Summable (fun n : ℕ => if L * x < (n : ℝ) then H F (n : ℝ) ^ m else 0) := by
    refine Summable.of_nonneg_of_le
      (fun n => by split_ifs; exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) m; exact le_rfl)
      (fun n => by split_ifs with hn; exact hpt n hn; simp)
      (hsum_rpow.mul_left (C_hi ^ m * H F (L * x) ^ m))
  refine ⟨hsum_H, ?_⟩
  -- Compare ∑_{n > L x} (n / (L x))^(-a) ≤ (1 + 1 / (a - 1)) * (L x)
  have hsum_tail_le : (∑' n : ℕ, if L * x < (n : ℝ) then ((n : ℝ) / (L * x)) ^ (-a) else 0) ≤
      (1 + 1 / (a - 1)) * (L * x) := by
    -- Reindex from n₀: {n | L * x < n} = {n | n₀ ≤ n}
    have hiff : ∀ n : ℕ, L * x < (n : ℝ) ↔ n₀ ≤ n := fun n => by
      constructor
      · intro h
        have hlt : ⌊L * x⌋₊ < n := (Nat.floor_lt hLx_pos.le).mpr h
        change ⌊L * x⌋₊ + 1 ≤ n; omega
      · intro h; exact lt_of_lt_of_le hn₀_gt (by exact_mod_cast h)
    have hreindex : (∑' n : ℕ, if L * x < (n : ℝ) then ((n : ℝ) / (L * x)) ^ (-a) else 0) =
        ∑' d : ℕ, (((n₀ + d : ℕ) : ℝ) / (L * x)) ^ (-a) := by
      have h1 : (fun n : ℕ => if L * x < (n : ℝ) then ((n : ℝ) / (L * x)) ^ (-a) else 0) =
          Set.indicator (Set.range (fun d : ℕ => n₀ + d)) (fun n => ((n : ℝ) / (L * x)) ^ (-a)) := by
        classical
        funext n; rw [Set.indicator_apply, Set.mem_range]
        by_cases h : L * x < (n : ℝ)
        · have hge : n₀ ≤ n := (hiff n).mp h
          rw [if_pos h, if_pos ⟨n - n₀, Nat.add_sub_of_le hge⟩]
        · rw [if_neg h, if_neg (by rintro ⟨d, rfl⟩; exact h ((hiff _).mpr (Nat.le_add_right n₀ d)))]
      rw [h1, tsum_indicator_range (fun _ _ h => Nat.add_left_cancel h)]
    rw [hreindex]
    have hsum_d : Summable (fun d : ℕ => (((n₀ + d : ℕ) : ℝ) / (L * x)) ^ (-a)) := by
      have h1 := hsum_rpow.comp_injective (show Function.Injective (fun d : ℕ => n₀ + d) from fun _ _ h => Nat.add_left_cancel h)
      refine h1.congr fun d => ?_
      dsimp only [Function.comp_def]
      exact if_pos ((hiff (n₀ + d)).mpr (Nat.le_add_right n₀ d))
    rw [hsum_d.tsum_eq_zero_add, Nat.add_zero]
    have hterm0 : ((n₀ : ℝ) / (L * x)) ^ (-a) ≤ L * x := by
      have h1 : ((n₀ : ℝ) / (L * x)) ^ (-a) ≤ (1 : ℝ) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos one_pos ((one_le_div hLx_pos).mpr hn₀_gt.le) (by linarith)
      rw [Real.one_rpow] at h1
      exact h1.trans hLx_ge1
    -- Bound tail ∑'_{d} ((n₀ + 1 + d) / (L x))^(-a) ≤ ∫_{Ioi (n₀)} (u / (L x))^(-a) ≤ (L x) / (a - 1)
    have htail_le : (∑' d : ℕ, (((n₀ + (d + 1) : ℕ) : ℝ) / (L * x)) ^ (-a)) ≤ (L * x) / (a - 1) := by
      have hint_Ioi : IntegrableOn (fun u : ℝ => (u / (L * x)) ^ (-a)) (Set.Ioi (L * x)) volume := by
        have h1 : IntegrableOn (fun u : ℝ => (L * x) ^ a * u ^ (-a)) (Set.Ioi (L * x)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) hLx_pos).const_mul _
        refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hu_pos : 0 < u := lt_trans hLx_pos hu
        dsimp only
        rw [Real.div_rpow hu_pos.le hLx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hLx_pos.le, neg_neg, mul_comm]
      have hdecomp : Set.Ioi (n₀ : ℝ) = ⋃ d : ℕ, Set.Ioc (((n₀ + d : ℕ) : ℝ)) (((n₀ + d + 1 : ℕ) : ℝ)) := by
        ext u; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · intro hu
          set k' : ℕ := ⌈u⌉₊
          have hk'_gt : n₀ < k' := Nat.lt_ceil.mpr hu
          refine ⟨k' - n₀ - 1, ?_, ?_⟩
          · have h1 : (k' - 1 : ℕ) < u := Nat.lt_ceil.mp (show k' - 1 < ⌈u⌉₊ by omega)
            have h2 : n₀ + (k' - n₀ - 1) = k' - 1 := by omega
            rw [h2]; exact h1
          · have h2 : n₀ + (k' - n₀ - 1) + 1 = k' := by omega
            rw [h2]; exact Nat.le_ceil u
        · rintro ⟨d, h1, _⟩; exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right n₀ d) h1
      have hdisj : Pairwise (Function.onFun Disjoint fun d : ℕ =>
          Set.Ioc (((n₀ + d : ℕ) : ℝ)) (((n₀ + d + 1 : ℕ) : ℝ))) := by
        intro d₁ d₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro u h1 h2
        simp only [Set.mem_Ioc] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((n₀ + d₁ + 1 : ℕ) : ℝ) ≤ ((n₀ + d₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : n₀ + d₁ + 1 ≤ n₀ + d₂)
          linarith
        · have : ((n₀ + d₂ + 1 : ℕ) : ℝ) ≤ ((n₀ + d₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : n₀ + d₂ + 1 ≤ n₀ + d₁)
          linarith
      have hsub_n0 : Set.Ioi (n₀ : ℝ) ⊆ Set.Ioi (L * x) := Set.Ioi_subset_Ioi hn₀_gt.le
      have hcell : ∀ d : ℕ, (((n₀ + (d + 1) : ℕ) : ℝ) / (L * x)) ^ (-a) ≤
          ∫ u in Set.Ioc (((n₀ + d : ℕ) : ℝ)) (((n₀ + d + 1 : ℕ) : ℝ)), (u / (L * x)) ^ (-a) := fun d => by
        have hsub_d : Set.Ioc (((n₀ + d : ℕ) : ℝ)) (((n₀ + d + 1 : ℕ) : ℝ)) ⊆ Set.Ioi (L * x) := fun u hu =>
          lt_of_lt_of_le hn₀_gt (le_trans (by exact_mod_cast Nat.le_add_right n₀ d) hu.1.le)
        have hconst : ∫ _u in Set.Ioc (((n₀ + d : ℕ) : ℝ)) (((n₀ + d + 1 : ℕ) : ℝ)),
            (((n₀ + (d + 1) : ℕ) : ℝ) / (L * x)) ^ (-a) =
            (((n₀ + (d + 1) : ℕ) : ℝ) / (L * x)) ^ (-a) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by push_cast; linarith)]
          push_cast; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hint_Ioi.mono_set hsub_d) measurableSet_Ioc fun u hu => ?_
        have hu_pos : 0 < u := lt_trans hLx_pos (hsub_d hu)
        have hu_le : u / (L * x) ≤ ((n₀ + (d + 1) : ℕ) : ℝ) / (L * x) := by
          refine div_le_div_of_nonneg_right ?_ hLx_pos.le
          have : n₀ + (d + 1) = n₀ + d + 1 := by omega
          rw [this]; exact hu.2
        exact Real.rpow_le_rpow_of_nonpos (div_pos hu_pos hLx_pos) hu_le (by linarith)
      have hsum_int := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj
        (by rw [← hdecomp]; exact hint_Ioi.mono_set hsub_n0))
      have hle1 : (∑' d : ℕ, (((n₀ + (d + 1) : ℕ) : ℝ) / (L * x)) ^ (-a)) ≤
          ∫ u in Set.Ioi (n₀ : ℝ), (u / (L * x)) ^ (-a) := by
        rw [hdecomp, integral_iUnion (fun _ => measurableSet_Ioc) hdisj
          (by rw [← hdecomp]; exact hint_Ioi.mono_set hsub_n0)]
        exact Summable.tsum_le_tsum hcell ((summable_nat_add_iff 1).mpr hsum_d) hsum_int.summable
      have hle2 : ∫ u in Set.Ioi (n₀ : ℝ), (u / (L * x)) ^ (-a) ≤
          ∫ u in Set.Ioi (L * x), (u / (L * x)) ^ (-a) :=
        setIntegral_mono_set hint_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
            Real.rpow_nonneg (div_nonneg (lt_trans hLx_pos hu).le hLx_pos.le) _)
          hsub_n0.eventuallyLE
      -- Let's compute ∫_{Ioi (L x)} (u / (L x))^(-a) = (L x) / (a - 1)
      have hval : ∫ u in Set.Ioi (L * x), (u / (L * x)) ^ (-a) = (L * x) / (a - 1) := by
        have hcongr : Set.EqOn (fun u : ℝ => (u / (L * x)) ^ (-a))
            (fun u : ℝ => (L * x) ^ a * u ^ (-a)) (Set.Ioi (L * x)) := fun u hu => by
          have hu_pos : 0 < u := lt_trans hLx_pos hu
          dsimp only
          rw [Real.div_rpow hu_pos.le hLx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hLx_pos.le, neg_neg, mul_comm]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith [ha_gt1]) hLx_pos]
        have h1 : (L * x) ^ a * (L * x) ^ (-a + 1) = L * x := by
          rw [← Real.rpow_add hLx_pos, show a + (-a + 1) = 1 by ring, Real.rpow_one]
        calc (L * x) ^ a * (-(L * x) ^ (-a + 1) / (-a + 1))
            = -((L * x) ^ a * (L * x) ^ (-a + 1)) / (-a + 1) := by ring
          _ = -(L * x) / (-a + 1) := by rw [h1]
          _ = (L * x) / (a - 1) := by rw [show -a + 1 = -(a - 1) by ring, neg_div_neg_eq]
      exact (hle1.trans hle2).trans_eq hval
    calc ((n₀ : ℝ) / (L * x)) ^ (-a) + ∑' d : ℕ, (((n₀ + (d + 1) : ℕ) : ℝ) / (L * x)) ^ (-a)
        ≤ L * x + (L * x) / (a - 1) := add_le_add hterm0 htail_le
      _ = (1 + 1 / (a - 1)) * (L * x) := by ring
  calc (∑' n : ℕ, if L * x < (n : ℝ) then H F (n : ℝ) ^ m else 0)
      ≤ ∑' n : ℕ, C_hi ^ m * H F (L * x) ^ m * (if L * x < (n : ℝ) then ((n : ℝ) / (L * x)) ^ (-a) else 0) :=
        Summable.tsum_le_tsum (fun n => by split_ifs with hn; exact hpt n hn; simp)
          hsum_H (hsum_rpow.mul_left _)
    _ = C_hi ^ m * H F (L * x) ^ m * (∑' n : ℕ, if L * x < (n : ℝ) then ((n : ℝ) / (L * x)) ^ (-a) else 0) :=
        tsum_mul_left
    _ ≤ C_hi ^ m * H F (L * x) ^ m * ((1 + 1 / (a - 1)) * (L * x)) :=
        mul_le_mul_of_nonneg_left hsum_tail_le (by positivity)
    _ = C * L * x * H F (L * x) ^ m := by dsimp only [C]; ring

/-- Intermediate band upper bound for `p = m * (α - 1) > 1` (`paper/summation.tex`, `\eqref{eq:bandbound}`):
    `Sband (L x < n < r T) h x ≤ C * L^(1 - p) * H(x)^(m + 1) + C * H(T)^m * r` eventually. -/
theorem band_sum_upper_p_gt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α h : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α) (hh : 0 < h)
    (hp_gt1 : 1 < (m : ℝ) * (α - 1))
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let p := (m : ℝ) * (α - 1)
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ᶠ x in atTop,
        Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x ≤
          C * L ^ (1 - p) * H F x ^ (m + 1) + C * H F (Tfn x) ^ m * r := by
  intro F Tfn p
  have hanti : Antitone F := tail_antitone μ (B 0)
  obtain ⟨C_q, hC_q_pos, hev_q⟩ := critical_power_bound hk hα hh (by
    have : 0 < p := by linarith
    linarith : 0 < p + 3) hQ hF hlight
  obtain ⟨C_2, hC_2_pos, hev_2⟩ := sum_H_pow_div_n_mul_pow_le hk hm hα hQ hF hlight
  obtain ⟨C_1, hC_1_pos, hev_1⟩ := sum_H_pow_tail_p_gt_one hm hα hp_gt1 hanti hF
  set C : ℝ := max (2 * C_q * C_1) (C_q * C_2)
  refine ⟨C, by positivity, fun L hL r hr hr1 => ?_⟩
  have hL_pos : 0 < L := by linarith
  have hHL_ratio : ∀ᶠ x in atTop, H F (L * x) ^ m ≤ 2 * L ^ (-p) * H F x ^ m := by
    have hunif := regularServiceTail_H_pow_uniform_compact (m := m) hα hL_pos le_rfl hanti hF 1 one_pos
    filter_upwards [hunif] with x hx
    simpa [show (1 + 1 : ℝ) = 2 by norm_num] using (hx L ⟨le_rfl, le_rfl⟩).2
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  filter_upwards [hev_q, hev_2 L hL r hr hr1, hev_1 L hL, hHL_ratio,
    eventually_ge_atTop (1 : ℝ),
    hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    regularServiceTail_pos hF] with x hq_x h2_x h1_x hHL_x hx_1 hTx_pos hFx_pos
  set N_hi : ℕ := ⌊r * Tfn x⌋₊
  have hfin_eq : ∀ g : ℕ → ℝ,
      (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then g n else 0) =
      ∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then g n else 0 := fun g => by
    refine tsum_eq_sum fun n hn => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩
    apply hn; rw [Finset.mem_Icc]
    have hLx1 : 1 ≤ L * x := one_le_mul_of_one_le_of_one_le hL hx_1
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith), Nat.le_floor h2.le⟩
  rw [Sband_eq_finset_sum (S := Finset.Icc 1 N_hi) (fun n ⟨h1, h2⟩ => Finset.mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith [one_le_mul_of_one_le_of_one_le hL hx_1]),
      Nat.le_floor h2.le⟩)]
  have hpt : ∀ n ∈ Finset.Icc 1 N_hi,
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then C_q * F x * H F (n : ℝ) ^ m else 0) +
      (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        C_q * ((H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3)) else 0) := fun n hn => by
    split_ifs with hcond
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn_le_T : (n : ℝ) ≤ Tfn x := hcond.2.le.trans (mul_le_of_le_one_left hTx_pos.le hr1)
      have hcp := hq_x n hn1 hn_le_T
      have hHm_nn : 0 ≤ H F (n : ℝ) ^ m := pow_nonneg (mul_nonneg hn_pos.le (tail_nonneg μ (B 0) _)) m
      calc (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x
          ≤ (H F (n : ℝ) ^ m / (n : ℝ)) * (C_q * (n : ℝ) * F x + C_q * ((n : ℝ) / Tfn x) ^ (p + 3)) :=
            mul_le_mul_of_nonneg_left hcp (div_nonneg hHm_nn hn_pos.le)
        _ = C_q * F x * H F (n : ℝ) ^ m +
            C_q * ((H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3)) := by field_simp [hn_pos.ne']
    · simp
  have hsum_split : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
      C_q * F x * (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) +
      C_q * (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    gcongr with n _
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hsum1_le : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) ≤
      C_1 * L * x * H F (L * x) ^ m := by
    rw [← hfin_eq]
    have hsub_sum : Summable (fun n : ℕ => if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m; exact le_rfl)
        (fun n => by split_ifs with h1 h2; exact le_rfl; exact absurd h1.1 h2; exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m; exact le_rfl)
        h1_x.1
    refine (Summable.tsum_le_tsum (fun n => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m
      · exact le_rfl) hsub_sum h1_x.1).trans h1_x.2
  have hL_pow : L * L ^ (-p) = L ^ (1 - p) := by
    rw [← Real.rpow_one_add' hL_pos.le (by linarith [hp_gt1]), ← sub_eq_add_neg]
  have hfirst : C_q * F x * (C_1 * L * x * H F (L * x) ^ m) ≤ C * L ^ (1 - p) * H F x ^ (m + 1) := by
    calc C_q * F x * (C_1 * L * x * H F (L * x) ^ m)
        ≤ C_q * F x * (C_1 * L * x * (2 * L ^ (-p) * H F x ^ m)) := by
          gcongr
      _ = (2 * C_q * C_1) * (L * L ^ (-p)) * ((x * F x) * H F x ^ m) := by ring
      _ = (2 * C_q * C_1) * L ^ (1 - p) * H F x ^ (m + 1) := by
          rw [hL_pow]; unfold H; rw [pow_succ']
      _ ≤ C * L ^ (1 - p) * H F x ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hL_pos.le _)) (pow_nonneg (mul_nonneg (by linarith) hFx_pos.le) _)
  have hsecond : C_q * (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0) ≤
      C * H F (Tfn x) ^ m * r := by
    rw [← hfin_eq]
    calc C_q * (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
            (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (p + 3) else 0)
        ≤ C_q * (C_2 * H F (Tfn x) ^ m * r) := mul_le_mul_of_nonneg_left h2_x hC_q_pos.le
      _ = (C_q * C_2) * H F (Tfn x) ^ m * r := by ring
      _ ≤ C * H F (Tfn x) ^ m * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)) m)) hr.le
  exact hsum_split.trans (add_le_add ((mul_le_mul_of_nonneg_left hsum1_le (by positivity)).trans hfirst) hsecond)

/-- Helper for `bounded_band_sum_upper_p_gt_one`: for `q = 2 * α + 2`,
    `(x / critTime(x))^q / H(x) → 0` as `x → ∞`. -/
lemma x_div_critTime_pow_div_H_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    Tendsto (fun x => (x / Tfn x) ^ (2 * α + 2) / H F x) atTop (𝓝 0) := by
  intro F Tfn
  have hanti : Antitone F := tail_antitone μ (B 0)
  by_cases hlt2 : α < 2
  · have hH0 := H_tendsto_zero_of_regularServiceTail hα hanti hF
    have hpow0 : Tendsto (fun x => H F x ^ (2 * α + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => y ^ (2 * α + 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 * α + 1))) :=
        (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 * α + 1)).continuousAt.tendsto
      rw [Real.zero_rpow (by linarith)] at h1
      exact h1.comp hH0
    refine hpow0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
    have hHx : 0 < H F x := mul_pos hx hFx
    have hT_eq : Tfn x = 1 / F x := by dsimp only [Tfn, critTime, T]; exact if_pos hlt2
    rw [hT_eq, one_div, div_inv_eq_mul]
    show H F x ^ (2 * α + 1) = H F x ^ (2 * α + 2) / H F x
    conv_rhs => rw [show (2 * α + 2 : ℝ) = (2 * α + 1) + 1 by ring, Real.rpow_add_one hHx.ne',
      mul_div_cancel_right₀ _ hHx.ne']
  · push Not at hlt2
    obtain ⟨C_V, hC_V_pos, hV_le⟩ := V_le_rpow_eventually hk hlt2 (by norm_num : (0 : ℝ) < 1 / 4) hQ hF hlight
    obtain ⟨y₀, hy₀_pos, C_lo, hC_lo_pos, _, _, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) hanti hF (by norm_num : (0 : ℝ) < 1 / 4)
    have hV_pos := (challenge_side_conditions hk hα hQ hF hlight).mono fun x hx => hx.2.1 hlt2
    have hpow0 : Tendsto (fun x : ℝ => (C_V ^ (2 * α + 2) * (C_lo * F y₀ * y₀ ^ (α + 1 / 4))⁻¹) *
        x ^ (-α / 2 - 9 / 4)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < α / 2 + 9 / 4)).const_mul
        (C_V ^ (2 * α + 2) * (C_lo * F y₀ * y₀ ^ (α + 1 / 4))⁻¹)
      simpa [mul_zero, show -(α / 2 + 9 / 4) = -α / 2 - 9 / 4 by ring] using h1
    refine squeeze_zero' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hV_pos] with x hx hFx hVx
      have hT_eq : Tfn x = x ^ (2 : ℕ) / V μ (A 0) (B 0) (k : ℝ) x := by
        dsimp only [Tfn, critTime, T]; exact if_neg (not_lt_of_ge hlt2)
      rw [hT_eq]
      exact div_nonneg (Real.rpow_nonneg (div_nonneg hx.le (div_nonneg (sq_nonneg x) hVx.le)) _)
        (mul_nonneg hx.le hFx.le)) ?_ hpow0
    filter_upwards [eventually_ge_atTop (max y₀ 1), regularServiceTail_pos hF, hV_pos, hV_le]
      with x hx_ge hFx hVx hVx_le
    have hx_y0 : y₀ ≤ x := le_trans (le_max_left _ _) hx_ge
    have hx_1 : 1 ≤ x := le_trans (le_max_right _ _) hx_ge
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx_1
    have hFy0_pos : 0 < F y₀ := lt_of_lt_of_le hFx (hanti hx_y0)
    have hT_eq : Tfn x = x ^ (2 : ℕ) / V μ (A 0) (B 0) (k : ℝ) x := by
      dsimp only [Tfn, critTime, T]; exact if_neg (not_lt_of_ge hlt2)
    have hratio_le : x / Tfn x ≤ C_V * x ^ (-(3 / 4 : ℝ)) := by
      rw [hT_eq, div_div_eq_mul_div, sq, mul_div_mul_left _ _ hx_pos.ne']
      calc V μ (A 0) (B 0) (k : ℝ) x / x ≤ (C_V * x ^ (1 / 4 : ℝ)) / x := div_le_div_of_nonneg_right hVx_le hx_pos.le
        _ = C_V * (x ^ (1 / 4 : ℝ) / x) := mul_div_assoc _ _ _
        _ = C_V * x ^ (-(3 / 4 : ℝ)) := by
            congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; congr 1; norm_num
    have hnum_le : (x / Tfn x) ^ (2 * α + 2) ≤ C_V ^ (2 * α + 2) * x ^ (-(3 / 2) * α - 3 / 2) := by
      have hT_pos : 0 < Tfn x := by rw [hT_eq]; exact div_pos (pow_pos hx_pos 2) hVx
      have h1 := Real.rpow_le_rpow (div_nonneg hx_pos.le hT_pos.le) hratio_le
        (z := 2 * α + 2) (by linarith [hα])
      rw [Real.mul_rpow hC_V_pos.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le] at h1
      exact h1.trans_eq (by congr 2; ring)
    have hpot_x := (hpot y₀ le_rfl (x / y₀) ((one_le_div hy₀_pos).mpr hx_y0)).1
    rw [div_mul_cancel₀ _ hy₀_pos.ne', le_div_iff₀ hFy0_pos] at hpot_x
    have hH_ge : (C_lo * F y₀ * y₀ ^ (α + 1 / 4)) * x ^ (3 / 4 - α) ≤ H F x := by
      unfold H
      have h1 : x * (x / y₀) ^ (-α - 1 / 4) = y₀ ^ (α + 1 / 4) * x ^ (3 / 4 - α) := by
        rw [Real.div_rpow hx_pos.le hy₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy₀_pos.le,
          show -(-α - 1 / 4) = α + 1 / 4 by ring]
        calc x * (x ^ (-α - 1 / 4) * y₀ ^ (α + 1 / 4))
            = y₀ ^ (α + 1 / 4) * (x ^ (-α - 1 / 4) * x) := by ring
          _ = y₀ ^ (α + 1 / 4) * x ^ (-α - 1 / 4 + 1) := by rw [← Real.rpow_add_one hx_pos.ne']
          _ = y₀ ^ (α + 1 / 4) * x ^ (3 / 4 - α) := by congr 2; ring
      calc (C_lo * F y₀ * y₀ ^ (α + 1 / 4)) * x ^ (3 / 4 - α)
          = C_lo * (y₀ ^ (α + 1 / 4) * x ^ (3 / 4 - α)) * F y₀ := by ring
        _ = C_lo * (x * (x / y₀) ^ (-α - 1 / 4)) * F y₀ := by rw [h1]
        _ = x * (C_lo * (x / y₀) ^ (-α - 1 / 4) * F y₀) := by ring
        _ ≤ x * F x := mul_le_mul_of_nonneg_left hpot_x hx_pos.le
    have hconst_pos : 0 < C_lo * F y₀ * y₀ ^ (α + 1 / 4) := by positivity
    calc (x / Tfn x) ^ (2 * α + 2) / H F x
        ≤ (C_V ^ (2 * α + 2) * x ^ (-(3 / 2) * α - 3 / 2)) /
            ((C_lo * F y₀ * y₀ ^ (α + 1 / 4)) * x ^ (3 / 4 - α)) :=
          div_le_div₀ (by positivity) hnum_le (mul_pos hconst_pos (Real.rpow_pos_of_pos hx_pos _)) hH_ge
      _ = (C_V ^ (2 * α + 2) * (C_lo * F y₀ * y₀ ^ (α + 1 / 4))⁻¹) *
            (x ^ (-(3 / 2) * α - 3 / 2) / x ^ (3 / 4 - α)) := by
          field_simp [hconst_pos.ne', (Real.rpow_pos_of_pos hx_pos _).ne']
      _ = (C_V ^ (2 * α + 2) * (C_lo * F y₀ * y₀ ^ (α + 1 / 4))⁻¹) * x ^ (-α / 2 - 9 / 4) := by
          rw [← Real.rpow_sub hx_pos]; congr 2; ring

/-- Bounded-band upper bound for `p = m * (α - 1) > 1` (used to prove `fluidCoefficient < ∞`):
    for a constant `C > 0` independent of `L₀` and `L`, for all `1 ≤ L₀ < L`,
    eventually `Sband (L₀ x < n ≤ L x) h x ≤ C * L₀^(1 - p) * H(x)^(m + 1)`. -/
theorem bounded_band_sum_upper_p_gt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α h : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α) (hh : 0 < h)
    (hp_gt1 : 1 < (m : ℝ) * (α - 1))
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let p := (m : ℝ) * (α - 1)
    ∃ C > 0, ∀ L₀ : ℝ, 1 ≤ L₀ → ∀ L : ℝ, L₀ < L →
      ∀ᶠ x in atTop,
        Sband μ k m A B (fun n => L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x) h x ≤
          C * L₀ ^ (1 - p) * H F x ^ (m + 1) := by
  intro F p
  set Tfn := critTime μ A B α k
  have hanti : Antitone F := tail_antitone μ (B 0)
  obtain ⟨C_q, hC_q_pos, hev_q⟩ := critical_power_bound hk hα hh (by linarith : 0 < 2 * α + 2) hQ hF hlight
  obtain ⟨C_1, hC_1_pos, hev_1⟩ := sum_H_pow_tail_p_gt_one hm hα hp_gt1 hanti hF
  obtain ⟨C_sum0, hC_sum0_pos, hev_sum0⟩ := sum_H_pow_div_n_O_H_pow hα hm hanti (fun _ => tail_nonneg μ (B 0) _) hF
  have hTx_div := critTime_div_x_tendsto_atTop hk hα hQ hF hlight
  have hratio0 := x_div_critTime_pow_div_H_tendsto_zero hk hα hQ hF hlight
  set C : ℝ := 2 * C_q * C_1 + 1
  refine ⟨C, by positivity, fun L₀ hL₀ L hL => ?_⟩
  have hL₀_pos : 0 < L₀ := by linarith
  have hL_pos : 0 < L := by linarith
  have hHL0_ratio : ∀ᶠ x in atTop, H F (L₀ * x) ^ m ≤ 2 * L₀ ^ (-p) * H F x ^ m := by
    have hunif := regularServiceTail_H_pow_uniform_compact (m := m) hα hL₀_pos le_rfl hanti hF 1 one_pos
    filter_upwards [hunif] with x hx
    simpa [show (1 + 1 : ℝ) = 2 by norm_num] using (hx L₀ ⟨le_rfl, le_rfl⟩).2
  have hsmall_second : ∀ᶠ x in atTop,
      C_q * C_sum0 * (2 * L₀ ^ (-p)) * L ^ (2 * α + 2) * ((x / Tfn x) ^ (2 * α + 2) / H F x) ≤ L₀ ^ (1 - p) := by
    have hlim : Tendsto (fun x =>
        C_q * C_sum0 * (2 * L₀ ^ (-p)) * L ^ (2 * α + 2) * ((x / Tfn x) ^ (2 * α + 2) / H F x))
        atTop (𝓝 0) := by
      simpa [mul_zero] using hratio0.const_mul (C_q * C_sum0 * (2 * L₀ ^ (-p)) * L ^ (2 * α + 2))
    exact hlim.eventually (ge_mem_nhds (Real.rpow_pos_of_pos hL₀_pos _))
  filter_upwards [hev_q, hev_1 L₀ hL₀, (Tendsto.const_mul_atTop hL₀_pos tendsto_id).eventually hev_sum0,
    hHL0_ratio, hsmall_second,
    hTx_div.eventually (eventually_ge_atTop L),
    eventually_ge_atTop (1 : ℝ), regularServiceTail_pos hF] with
    x hq_x h1_x hsum0_x hHL0_x hsec_x hTx_geL hx_1 hFx_pos
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx_1
  have hHx_pos : 0 < H F x := mul_pos hx_pos hFx_pos
  have hLx_le_T : L * x ≤ Tfn x := (le_div_iff₀ hx_pos).mp hTx_geL
  have hTx_pos : 0 < Tfn x := lt_of_lt_of_le (mul_pos hL_pos hx_pos) hLx_le_T
  set N_hi : ℕ := ⌊L * x⌋₊
  have hfin_eq : ∀ g : ℕ → ℝ,
      (∑' n : ℕ, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then g n else 0) =
      ∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then g n else 0 := fun g => by
    refine tsum_eq_sum fun n hn => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩
    apply hn; rw [Finset.mem_Icc]
    have hLx1 : 1 ≤ L₀ * x := one_le_mul_of_one_le_of_one_le hL₀ hx_1
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith), Nat.le_floor h2⟩
  rw [Sband_eq_finset_sum (S := Finset.Icc 1 N_hi) (fun n ⟨h1, h2⟩ => Finset.mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith [one_le_mul_of_one_le_of_one_le hL₀ hx_1]),
      Nat.le_floor h2⟩)]
  have hpt : ∀ n ∈ Finset.Icc 1 N_hi,
      (if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
      (if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then C_q * F x * H F (n : ℝ) ^ m else 0) +
      (if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then
        C_q * (L * x / Tfn x) ^ (2 * α + 2) * (H F (n : ℝ) ^ m / (n : ℝ)) else 0) := fun n hn => by
    split_ifs with hcond
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn_le_T : (n : ℝ) ≤ Tfn x := hcond.2.trans hLx_le_T
      have hcp := hq_x n hn1 hn_le_T
      have hpow_le : ((n : ℝ) / Tfn x) ^ (2 * α + 2) ≤ (L * x / Tfn x) ^ (2 * α + 2) :=
        Real.rpow_le_rpow (div_nonneg hn_pos.le hTx_pos.le) (div_le_div_of_nonneg_right hcond.2 hTx_pos.le) (by linarith)
      have hHm_nn : 0 ≤ H F (n : ℝ) ^ m := pow_nonneg (mul_nonneg hn_pos.le (tail_nonneg μ (B 0) _)) m
      calc (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x
          ≤ (H F (n : ℝ) ^ m / (n : ℝ)) * (C_q * (n : ℝ) * F x + C_q * (L * x / Tfn x) ^ (2 * α + 2)) :=
            mul_le_mul_of_nonneg_left (hcp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le hC_q_pos.le)))
              (div_nonneg hHm_nn hn_pos.le)
        _ = C_q * F x * H F (n : ℝ) ^ m +
            C_q * (L * x / Tfn x) ^ (2 * α + 2) * (H F (n : ℝ) ^ m / (n : ℝ)) := by field_simp [hn_pos.ne']
    · simp
  have hsum_split : (∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then
        (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
      C_q * F x * (∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then H F (n : ℝ) ^ m else 0) +
      C_q * (L * x / Tfn x) ^ (2 * α + 2) * (∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then
        H F (n : ℝ) ^ m / (n : ℝ) else 0) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    gcongr with n _
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hsum1_le : (∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then H F (n : ℝ) ^ m else 0) ≤
      C_1 * L₀ * x * H F (L₀ * x) ^ m := by
    rw [← hfin_eq]
    have hsub_s : Summable (fun n : ℕ => if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then H F (n : ℝ) ^ m else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m; exact le_rfl)
        (fun n => by split_ifs with h1 h2; exact le_rfl; exact absurd h1.1 h2; exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m; exact le_rfl)
        h1_x.1
    refine (Summable.tsum_le_tsum (fun n => by
      split_ifs with h1 h2; exact le_rfl; exact absurd h1.1 h2
      exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m; exact le_rfl)
      hsub_s h1_x.1).trans h1_x.2
  have hsum2_le : (∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then H F (n : ℝ) ^ m / (n : ℝ) else 0) ≤
      C_sum0 * H F (L₀ * x) ^ m := by
    rw [← hfin_eq]
    have hnn : ∀ n : ℕ, 0 ≤ H F (n : ℝ) ^ m / (n : ℝ) := fun n =>
      div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m) (Nat.cast_nonneg _)
    have hsub_s : Summable (fun n : ℕ => if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then H F (n : ℝ) ^ m / (n : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact hnn n; exact le_rfl)
        (fun n => by split_ifs with h1 h2; exact le_rfl; exact absurd h1.1 h2; exact hnn n; exact le_rfl)
        hsum0_x.1
    refine (Summable.tsum_le_tsum (fun n => by
      split_ifs with h1 h2; exact le_rfl; exact absurd h1.1 h2; exact hnn n; exact le_rfl)
      hsub_s hsum0_x.1).trans hsum0_x.2
  have hL0_pow : L₀ * L₀ ^ (-p) = L₀ ^ (1 - p) := by
    rw [← Real.rpow_one_add' hL₀_pos.le (by linarith [hp_gt1]), ← sub_eq_add_neg]
  have hfirst : C_q * F x * (C_1 * L₀ * x * H F (L₀ * x) ^ m) ≤ (2 * C_q * C_1) * L₀ ^ (1 - p) * H F x ^ (m + 1) := by
    calc C_q * F x * (C_1 * L₀ * x * H F (L₀ * x) ^ m)
        ≤ C_q * F x * (C_1 * L₀ * x * (2 * L₀ ^ (-p) * H F x ^ m)) := by gcongr
      _ = (2 * C_q * C_1) * (L₀ * L₀ ^ (-p)) * ((x * F x) * H F x ^ m) := by ring
      _ = (2 * C_q * C_1) * L₀ ^ (1 - p) * H F x ^ (m + 1) := by rw [hL0_pow]; unfold H; rw [pow_succ']
  have hsecond : C_q * (L * x / Tfn x) ^ (2 * α + 2) * (C_sum0 * H F (L₀ * x) ^ m) ≤
      L₀ ^ (1 - p) * H F x ^ (m + 1) := by
    have hsplit_pow : (L * x / Tfn x) ^ (2 * α + 2) = L ^ (2 * α + 2) * (x / Tfn x) ^ (2 * α + 2) := by
      rw [mul_div_assoc, Real.mul_rpow hL_pos.le (div_nonneg hx_pos.le hTx_pos.le)]
    calc C_q * (L * x / Tfn x) ^ (2 * α + 2) * (C_sum0 * H F (L₀ * x) ^ m)
        ≤ C_q * (L ^ (2 * α + 2) * (x / Tfn x) ^ (2 * α + 2)) * (C_sum0 * (2 * L₀ ^ (-p) * H F x ^ m)) := by
          rw [hsplit_pow]; gcongr
      _ = (C_q * C_sum0 * (2 * L₀ ^ (-p)) * L ^ (2 * α + 2) * ((x / Tfn x) ^ (2 * α + 2) / H F x)) *
            (H F x * H F x ^ m) := by field_simp [hHx_pos.ne']
      _ ≤ L₀ ^ (1 - p) * H F x ^ (m + 1) := by
          rw [← pow_succ']; exact mul_le_mul_of_nonneg_right hsec_x (pow_nonneg hHx_pos.le (m + 1))
  calc (∑ n ∈ Finset.Icc 1 N_hi, if L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0)
      ≤ (2 * C_q * C_1) * L₀ ^ (1 - p) * H F x ^ (m + 1) + L₀ ^ (1 - p) * H F x ^ (m + 1) :=
        hsum_split.trans (add_le_add ((mul_le_mul_of_nonneg_left hsum1_le (by positivity)).trans hfirst)
          ((mul_le_mul_of_nonneg_left hsum2_le (by positivity)).trans hsecond))
    _ = C * L₀ ^ (1 - p) * H F x ^ (m + 1) := by dsimp only [C]; ring

set_option maxHeartbeats 400000 in
/-- At `p = m * (α - 1) = 1`, for any fixed `L ≥ 1` and `0 < r ≤ 1`,
    `(∑_{L x < n < r T(x)} H(n)^m) / (∫ u in x..T(x), H(u)^m) → 1` as `x → ∞`. -/
lemma sum_H_pow_band_div_G_tendsto_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α L r : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α)
    (hp1 : (m : ℝ) * (α - 1) = 1) (hL : 1 ≤ L) (hr : 0 < r) (hr1 : r ≤ 1)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let G := fun x : ℝ => ∫ u in x..Tfn x, H F u ^ m
    Tendsto (fun x =>
      (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) / G x)
      atTop (𝓝 1) := by
  intro F Tfn G
  have _ := hm
  have hanti : Antitone F := tail_antitone μ (B 0)
  have hF_nn : ∀ u, 0 ≤ F u := fun u => tail_nonneg μ (B 0) u
  have hH_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun u => H F u ^ m) volume a b :=
    fun a b ha hab => H_pow_intervalIntegrable hanti hF_nn m ha hab
  obtain ⟨hG_pos, hxG0, hTG0⟩ := p_eq_one_endpoint_littleO hk hm hα hp1 hQ hF hlight
  have hTx := critTime_div_x_tendsto_atTop hk hα hQ hF hlight
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  -- Step 1: ∫ u in (L * x)..(r * Tfn x), H F u ^ m / G x → 1
  -- and even ∫ u in (L * x + 2)..(r * Tfn x - 2), H F u ^ m / G x → 1 and ∫ u in (L * x - 1)..(r * Tfn x + 1), ... → 1
  have hL_pos : 0 < L := by linarith
  have hleft_o : Tendsto (fun x => (∫ u in x..(L * x + 2), H F u ^ m) / G x) atTop (𝓝 0) := by
    have hunif := regularServiceTail_H_pow_uniform_compact (m := m) hα one_pos (by linarith : 1 ≤ L + 2) hanti hF 1 one_pos
    have hbd : ∀ᶠ x in atTop, 0 ≤ (∫ u in x..(L * x + 2), H F u ^ m) / G x ∧
        (∫ u in x..(L * x + 2), H F u ^ m) / G x ≤ (2 * (L + 2)) * (x * H F x ^ m / G x) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), regularServiceTail_pos hF, hG_pos, hunif]
        with x hx1 hFx hGx hu
      have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx1
      have hle : x ≤ L * x + 2 := by nlinarith
      have hle2 : L * x + 2 ≤ (L + 2) * x := by nlinarith
      have hint_nn : 0 ≤ ∫ u in x..(L * x + 2), H F u ^ m :=
        intervalIntegral.integral_nonneg hle (fun u hu => pow_nonneg (mul_nonneg (le_trans hx_pos.le hu.1) (hF_nn u)) m)
      refine ⟨div_nonneg hint_nn hGx.le, ?_⟩
      have hpt : ∀ u ∈ Set.Icc x (L * x + 2), H F u ^ m ≤ 2 * H F x ^ m := fun u hux => by
        have ht_mem : u / x ∈ Set.Icc 1 (L + 2) :=
          ⟨(one_le_div hx_pos).mpr hux.1, (div_le_iff₀ hx_pos).mpr (hux.2.trans hle2)⟩
        have h1 := (hu (u / x) ht_mem).2
        rw [div_mul_cancel₀ _ hx_pos.ne', show (1 + 1 : ℝ) = 2 by norm_num, hp1] at h1
        have h2 : (u / x) ^ (-(1 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ ht_mem.1
        calc H F u ^ m ≤ 2 * (u / x) ^ (-(1 : ℝ)) * H F x ^ m := h1
          _ ≤ 2 * 1 * H F x ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
                (pow_nonneg (mul_nonneg hx_pos.le hFx.le) m)
          _ = 2 * H F x ^ m := by ring
      have hint_le : ∫ u in x..(L * x + 2), H F u ^ m ≤ (2 * (L + 2)) * (x * H F x ^ m) := by
        calc ∫ u in x..(L * x + 2), H F u ^ m
            ≤ ∫ _u in x..(L * x + 2), 2 * H F x ^ m :=
              intervalIntegral.integral_mono_on hle (hH_int _ _ hx_pos.le hle) intervalIntegrable_const hpt
          _ = (L * x + 2 - x) * (2 * H F x ^ m) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ((L + 2) * x) * (2 * H F x ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg hx_pos.le hFx.le) m))
          _ = (2 * (L + 2)) * (x * H F x ^ m) := by ring
      calc (∫ u in x..(L * x + 2), H F u ^ m) / G x
          ≤ ((2 * (L + 2)) * (x * H F x ^ m)) / G x := div_le_div_of_nonneg_right hint_le hGx.le
        _ = (2 * (L + 2)) * (x * H F x ^ m / G x) := by ring
    exact squeeze_zero' (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
      (by simpa [mul_zero] using hxG0.const_mul (2 * (L + 2)))
  have hright_o : Tendsto (fun x => (∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m) / G x) atTop (𝓝 0) := by
    have hunif := regularServiceTail_H_pow_uniform_compact (m := m) hα (by positivity : 0 < r / 2)
      (by linarith : r / 2 ≤ 1) hanti hF 1 one_pos
    have hbd : ∀ᶠ x in atTop, 0 ≤ (∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m) / G x ∧
        (∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m) / G x ≤ (4 / r) * (Tfn x * H F (Tfn x) ^ m / G x) := by
      filter_upwards [hT_atTop.eventually (eventually_ge_atTop (4 / r)),
        hT_atTop.eventually (regularServiceTail_pos hF), hG_pos, hT_atTop.eventually hunif]
        with x hTx_ge hFTx hGx hu
      have hTx_pos : 0 < Tfn x := lt_of_lt_of_le (by positivity) hTx_ge
      have h2_le : 2 ≤ (r / 2) * Tfn x := by
        have := mul_le_mul_of_nonneg_left hTx_ge (by positivity : 0 ≤ r / 2)
        have h1 : (r / 2) * (4 / r) = 2 := by field_simp [hr.ne']; ring
        linarith
      have hlo_ge : (r / 2) * Tfn x ≤ r * Tfn x - 2 := by linarith
      have hle : r * Tfn x - 2 ≤ Tfn x := by nlinarith
      have hlo_pos : 0 < r * Tfn x - 2 := lt_of_lt_of_le (by positivity) hlo_ge
      have hint_nn : 0 ≤ ∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m :=
        intervalIntegral.integral_nonneg hle (fun u hu => pow_nonneg (mul_nonneg (le_trans hlo_pos.le hu.1) (hF_nn u)) m)
      refine ⟨div_nonneg hint_nn hGx.le, ?_⟩
      have hpt : ∀ u ∈ Set.Icc (r * Tfn x - 2) (Tfn x), H F u ^ m ≤ (4 / r) * H F (Tfn x) ^ m := fun u huT => by
        have ht_mem : u / Tfn x ∈ Set.Icc (r / 2) 1 :=
          ⟨(le_div_iff₀ hTx_pos).mpr (hlo_ge.trans huT.1), (div_le_one hTx_pos).mpr huT.2⟩
        have h1 := (hu (u / Tfn x) ht_mem).2
        rw [div_mul_cancel₀ _ hTx_pos.ne', show (1 + 1 : ℝ) = 2 by norm_num, hp1] at h1
        have h2 : (u / Tfn x) ^ (-(1 : ℝ)) ≤ 2 / r := by
          rw [Real.rpow_neg_one]
          have := inv_anti₀ (by positivity : 0 < r / 2) ht_mem.1
          simpa [inv_div] using this
        calc H F u ^ m ≤ 2 * (u / Tfn x) ^ (-(1 : ℝ)) * H F (Tfn x) ^ m := h1
          _ ≤ 2 * (2 / r) * H F (Tfn x) ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
                (pow_nonneg (mul_nonneg hTx_pos.le hFTx.le) m)
          _ = (4 / r) * H F (Tfn x) ^ m := by ring
      have hint_le : ∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m ≤ (4 / r) * (Tfn x * H F (Tfn x) ^ m) := by
        calc ∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m
            ≤ ∫ _u in (r * Tfn x - 2)..(Tfn x), (4 / r) * H F (Tfn x) ^ m :=
              intervalIntegral.integral_mono_on hle (hH_int _ _ hlo_pos.le hle) intervalIntegrable_const hpt
          _ = (Tfn x - (r * Tfn x - 2)) * ((4 / r) * H F (Tfn x) ^ m) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ Tfn x * ((4 / r) * H F (Tfn x) ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hTx_pos.le hFTx.le) m))
          _ = (4 / r) * (Tfn x * H F (Tfn x) ^ m) := by ring
      calc (∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m) / G x
          ≤ ((4 / r) * (Tfn x * H F (Tfn x) ^ m)) / G x := div_le_div_of_nonneg_right hint_le hGx.le
        _ = (4 / r) * (Tfn x * H F (Tfn x) ^ m / G x) := by ring
    exact squeeze_zero' (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
      (by simpa [mul_zero] using hTG0.const_mul (4 / r))
  -- Step 2: Elementary comparison between ∑_{L x < n < r T} H(n)^m and ∫_{L x + 2}^{r T - 2} H^m ≤ G x
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick N_m large enough so (1 - 1/N_m)^m ≥ 1/(1 + ε/4) and (1 + 1/(N_m - 1))^m ≤ 1 + ε/4
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hcont_lo : ContinuousAt (fun t : ℝ => (1 - t) ^ m) 0 := by fun_prop
  have hcont_hi : ContinuousAt (fun t : ℝ => (1 + t) ^ m) 0 := by fun_prop
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := Metric.continuousAt_iff.mp hcont_lo (δ / 2) (by positivity)
  obtain ⟨t₂, ht₂_pos, ht₂⟩ := Metric.continuousAt_iff.mp hcont_hi (δ / 2) (by positivity)
  set M_step : ℝ := max (max (2 / t₁) (2 / t₂)) 4
  have hM_ge4 : 4 ≤ M_step := le_max_right _ _
  have hev_left := hleft_o.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 4))
  have hev_right := hright_o.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 4))
  have hev_xG := hxG0.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / (4 * (L + 1) ^ m)))
  have hev_all := (((((((eventually_ge_atTop (max M_step 2)).and hG_pos).and
    (hTx.eventually (eventually_ge_atTop ((L + 6) / r)))).and
    (hT_atTop.eventually (eventually_ge_atTop (4 / r)))).and hev_left).and hev_right).and hev_xG)
  rcases eventually_atTop.mp hev_all with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun x hx => ?_⟩
  rcases hX₀ x hx with ⟨⟨⟨⟨⟨⟨hx_ge, hGx⟩, hTx_ge⟩, hT_ge4r⟩, hlo_ball⟩, hhi_ball⟩, hxG_ball⟩
  have hx_M : M_step ≤ x := le_trans (le_max_left _ _) hx_ge
  have hx_2 : 2 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hx_pos : 0 < x := by linarith
  have hTx_pos : 0 < Tfn x := lt_of_lt_of_le (by positivity) hT_ge4r
  have hLx_ge_M : M_step ≤ L * x := le_trans hx_M (le_mul_of_one_le_left hx_pos.le hL)
  have hrT_ge : L * x + 6 ≤ r * Tfn x := by
    have h1 := (le_div_iff₀ hx_pos).mp hTx_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : r * ((L + 6) / r * x) = (L + 6) * x := by field_simp [hr.ne']
    nlinarith [h2, h3, hx_2]
  set n_lo : ℕ := ⌊L * x⌋₊ + 1
  set n_hi : ℕ := ⌈r * Tfn x⌉₊ - 1
  have hn_lo_gt : L * x < (n_lo : ℝ) := by
    dsimp only [n_lo]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hn_lo_le : (n_lo : ℝ) ≤ L * x + 1 := by
    dsimp only [n_lo]; rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ L * x)]
  have hn_hi_lt : (n_hi : ℝ) < r * Tfn x := by
    have hceil_pos : 1 ≤ ⌈r * Tfn x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith) |>.ne')
    dsimp only [n_hi]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r * Tfn x)]
  have hn_hi_ge : r * Tfn x - 1 ≤ (n_hi : ℝ) := by
    have hceil_pos : 1 ≤ ⌈r * Tfn x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith) |>.ne')
    dsimp only [n_hi]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.le_ceil (r * Tfn x)]
  have hn_lo_lt_hi : n_lo + 1 ≤ n_hi := by
    have : (n_lo : ℝ) + 1 < (n_hi : ℝ) := by linarith
    exact_mod_cast this.le
  have hfin_band : (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) =
      ∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m := by
    have hiff : ∀ n : ℕ, (L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) ↔ n ∈ Finset.Icc n_lo n_hi := fun n => by
      rw [Finset.mem_Icc]; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · dsimp only [n_lo]
          exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity : 0 ≤ L * x)).mpr h1)
        · dsimp only [n_hi]
          have hlt : n < ⌈r * Tfn x⌉₊ := Nat.lt_ceil.mpr h2
          omega
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_lt_of_le hn_lo_gt (by exact_mod_cast h1), lt_of_le_of_lt (by exact_mod_cast h2) hn_hi_lt⟩
    rw [tsum_eq_sum (s := Finset.Icc n_lo n_hi) (fun n hn => by rw [if_neg]; exact fun h => hn ((hiff n).mp h))]
    refine Finset.sum_congr rfl fun n hn => by rw [if_pos ((hiff n).mpr hn)]
  -- Elementary cell inequalities on [n - 1, n] for all n ≥ n_lo
  have hcell_lo : ∀ n ∈ Finset.Icc n_lo n_hi,
      (1 - δ / 2) * H F (n : ℝ) ^ m ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), H F u ^ m := fun n hn => by
    have hn_ge : n_lo ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_real : M_step ≤ (n : ℝ) := le_trans hLx_ge_M (le_trans hn_lo_gt.le (by exact_mod_cast hn_ge))
    have hn1 : 1 ≤ n := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hinv_lt : 1 / (n : ℝ) < t₁ := by
      have h1 : 2 / t₁ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_real
      have := (div_le_iff₀ ht₁_pos).mp h1
      rw [div_lt_iff₀ hn_pos]; nlinarith
    have h1m : 1 - δ / 2 ≤ (1 - 1 / (n : ℝ)) ^ m := by
      have h1 := ht₁ (show dist (1 / (n : ℝ)) 0 < t₁ by
        simpa [Real.dist_eq, abs_of_pos (div_pos one_pos hn_pos)] using hinv_lt)
      simp only [sub_zero, one_pow, Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hle_end : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hconst : ∫ _u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 - δ / 2) * H F (n : ℝ) ^ m =
        (1 - δ / 2) * H F (n : ℝ) ^ m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle_end intervalIntegrable_const
      (hH_int _ _ (Nat.cast_nonneg _) hle_end) fun u hu => ?_
    have h1m_eq : (1 - 1 / (n : ℝ)) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one, sub_mul, one_mul, one_div_mul_cancel hn_pos.ne']
    have hu_ge : (1 - 1 / (n : ℝ)) * H F (n : ℝ) ≤ H F u := by
      unfold H
      calc (1 - 1 / (n : ℝ)) * ((n : ℝ) * F (n : ℝ))
          = ((n - 1 : ℕ) : ℝ) * F (n : ℝ) := by rw [← mul_assoc, h1m_eq]
        _ ≤ u * F u := mul_le_mul hu.1 (hanti hu.2) (hF_nn _) (le_trans (Nat.cast_nonneg _) hu.1)
    have hpow := pow_le_pow_left₀ (mul_nonneg (by rw [sub_nonneg]; exact div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le)
      (mul_nonneg hn_pos.le (hF_nn _))) hu_ge m
    conv_lhs at hpow => rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right h1m (pow_nonneg (mul_nonneg hn_pos.le (hF_nn _)) m)).trans hpow
  have hcell_hi : ∀ n ∈ Finset.Icc (n_lo + 1) n_hi,
      ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), H F u ^ m ≤ (1 + δ / 2) * H F ((n - 1 : ℕ) : ℝ) ^ m := fun n hn => by
    have hn_ge : n_lo + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1_real : M_step ≤ ((n - 1 : ℕ) : ℝ) :=
      le_trans hLx_ge_M (le_trans hn_lo_gt.le (by exact_mod_cast (by omega : n_lo ≤ n - 1)))
    have hn1_ge1 : 1 ≤ n - 1 := by
      have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast h1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1_ge1
    have hinv_lt : 1 / ((n - 1 : ℕ) : ℝ) < t₂ := by
      have h1 : 2 / t₂ ≤ ((n - 1 : ℕ) : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn1_real
      have := (div_le_iff₀ ht₂_pos).mp h1
      rw [div_lt_iff₀ hn1_pos]; nlinarith
    have h1p : (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ m ≤ 1 + δ / 2 := by
      have h1 := ht₂ (show dist (1 / ((n - 1 : ℕ) : ℝ)) 0 < t₂ by
        simpa [Real.dist_eq, abs_of_pos (div_pos one_pos hn1_pos)] using hinv_lt)
      simp only [add_zero, one_pow, Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have hn1 : 1 ≤ n := by omega
    have hle_end : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hconst : ∫ _u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 + δ / 2) * H F ((n - 1 : ℕ) : ℝ) ^ m =
        (1 + δ / 2) * H F ((n - 1 : ℕ) : ℝ) ^ m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle_end (hH_int _ _ (Nat.cast_nonneg _) hle_end)
      intervalIntegrable_const fun u hu => ?_
    have h1p_eq : (1 + 1 / ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      rw [add_mul, one_mul, one_div_mul_cancel hn1_pos.ne', hcast]
    have hu_le : H F u ≤ (1 + 1 / ((n - 1 : ℕ) : ℝ)) * H F ((n - 1 : ℕ) : ℝ) := by
      unfold H
      calc u * F u ≤ (n : ℝ) * F ((n - 1 : ℕ) : ℝ) :=
            mul_le_mul hu.2 (hanti hu.1) (hF_nn _) (by positivity)
        _ = (1 + 1 / ((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) * F ((n - 1 : ℕ) : ℝ)) := by
            rw [← mul_assoc, h1p_eq]
    have hpow := pow_le_pow_left₀ (mul_nonneg (le_trans (Nat.cast_nonneg _) hu.1) (hF_nn _)) hu_le m
    conv_rhs at hpow => rw [mul_pow]
    exact hpow.trans (mul_le_mul_of_nonneg_right h1p (pow_nonneg (mul_nonneg hn1_pos.le (hF_nn _)) m))
  -- Telescoping sum helper on Finset.Icc a b
  have htelescope : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (∑ n ∈ Finset.Icc a b, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), H F u ^ m) =
        ∫ u in ((a - 1 : ℕ) : ℝ)..(b : ℝ), H F u ^ m := fun a b ha hab => by
    have hshift : (∑ n ∈ Finset.Icc a b, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), H F u ^ m) =
        ∑ j ∈ Finset.range (b + 1 - a), ∫ u in (((a - 1 + j : ℕ) : ℝ))..(((a - 1 + (j + 1) : ℕ) : ℝ)), H F u ^ m := by
      refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Finset.mem_Icc] at hn; congr 2 <;> exact_mod_cast (by omega)
    rw [hshift, intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => hH_int _ _ (Nat.cast_nonneg _) (by exact_mod_cast (by omega)))]
    congr 2; exact_mod_cast (by omega)
  have hn_lo_ge1 : 1 ≤ n_lo := by dsimp only [n_lo]; omega
  -- Upper bound on ∑_{n_lo}^{n_hi} H(n)^m: split off n = n_lo (≤ 2 * H(x)^m = o(G(x))),
  -- then ∑_{n_lo + 1}^{n_hi} H(n)^m ≤ (1 - δ/2)⁻¹ * ∫_{n_lo}^{n_hi} H^m ≤ (1 - δ/2)⁻¹ * G(x)!
  have hsum_upper : (∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m) / G x ≤ (1 - δ / 2)⁻¹ + δ / 4 := by
    have hsplit : ∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m =
        H F (n_lo : ℝ) ^ m + ∑ n ∈ Finset.Icc (n_lo + 1) n_hi, H F (n : ℝ) ^ m := by
      have hIcc : Finset.Icc n_lo n_hi = insert n_lo (Finset.Icc (n_lo + 1) n_hi) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have htail_le : (1 - δ / 2) * (∑ n ∈ Finset.Icc (n_lo + 1) n_hi, H F (n : ℝ) ^ m) ≤ G x := by
      have h1 : (1 - δ / 2) * (∑ n ∈ Finset.Icc (n_lo + 1) n_hi, H F (n : ℝ) ^ m) ≤
          ∫ u in (n_lo : ℝ)..(n_hi : ℝ), H F u ^ m := by
        rw [Finset.mul_sum]
        have ht := htelescope (n_lo + 1) n_hi (by omega) hn_lo_lt_hi
        simp only [Nat.add_sub_cancel] at ht
        rw [← ht]
        exact Finset.sum_le_sum fun n hn => hcell_lo n (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩)
      have hx_le_nlo : x ≤ (n_lo : ℝ) := le_trans (le_mul_of_one_le_left hx_pos.le hL) hn_lo_gt.le
      have hnhi_le_T : (n_hi : ℝ) ≤ Tfn x := hn_hi_lt.le.trans (mul_le_of_le_one_left hTx_pos.le hr1)
      have hsub_int : ∫ u in (n_lo : ℝ)..(n_hi : ℝ), H F u ^ m ≤ G x := by
        dsimp only [G]
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (n_lo : ℝ) hx_pos.le hx_le_nlo) (hH_int (n_lo : ℝ) (n_hi : ℝ) (by positivity) (by exact_mod_cast (by omega : n_lo ≤ n_hi)))
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (n_hi : ℝ) hx_pos.le (hx_le_nlo.trans (by exact_mod_cast (by omega : n_lo ≤ n_hi))))
          (hH_int (n_hi : ℝ) (Tfn x) (by positivity) hnhi_le_T)
        have hnn1 : 0 ≤ ∫ u in x..(n_lo : ℝ), H F u ^ m :=
          intervalIntegral.integral_nonneg hx_le_nlo (fun u hu => pow_nonneg (mul_nonneg (le_trans hx_pos.le hu.1) (hF_nn u)) m)
        have hnn2 : 0 ≤ ∫ u in (n_hi : ℝ)..(Tfn x), H F u ^ m :=
          intervalIntegral.integral_nonneg hnhi_le_T (fun u hu => pow_nonneg (mul_nonneg (le_trans (Nat.cast_nonneg _) hu.1) (hF_nn u)) m)
        linarith
      exact h1.trans hsub_int
    have htail_div : (∑ n ∈ Finset.Icc (n_lo + 1) n_hi, H F (n : ℝ) ^ m) / G x ≤ (1 - δ / 2)⁻¹ := by
      have h1md : 0 < 1 - δ / 2 := by linarith [min_le_right (ε / 4) (1 / 2)]
      rw [div_le_iff₀ hGx, inv_mul_eq_div, le_div_iff₀' h1md]
      exact htail_le
    -- Bound the single term H(n_lo)^m / G x ≤ (L + 1)^m * (x * H(x)^m / G x) < δ / 4
    have hfirst_le : H F (n_lo : ℝ) ^ m / G x ≤ δ / 4 := by
      have hx_le_nlo : x ≤ (n_lo : ℝ) := le_trans (le_mul_of_one_le_left hx_pos.le hL) hn_lo_gt.le
      have hnlo_le_Lx1 : (n_lo : ℝ) ≤ (L + 1) * x := by nlinarith
      have hH_nlo : H F (n_lo : ℝ) ≤ (L + 1) * H F x := by
        unfold H
        calc (n_lo : ℝ) * F (n_lo : ℝ)
            ≤ ((L + 1) * x) * F x := mul_le_mul hnlo_le_Lx1 (hanti hx_le_nlo) (hF_nn _) (by positivity)
          _ = (L + 1) * (x * F x) := by ring
      have hHm_nlo : H F (n_lo : ℝ) ^ m ≤ (L + 1) ^ m * (x * H F x ^ m) := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) hH_nlo m
        conv_rhs at h1 => rw [mul_pow]
        have hx1 : H F x ^ m ≤ x * H F x ^ m :=
          le_mul_of_one_le_left (pow_nonneg (mul_nonneg hx_pos.le (hF_nn _)) m) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left hx1 (by positivity))
      have hxG_lt : x * H F x ^ m / G x < δ / (4 * (L + 1) ^ m) := by
        rw [Real.dist_eq, sub_zero] at hxG_ball
        exact (abs_lt.mp hxG_ball).2
      calc H F (n_lo : ℝ) ^ m / G x
          ≤ ((L + 1) ^ m * (x * H F x ^ m)) / G x := div_le_div_of_nonneg_right hHm_nlo hGx.le
        _ = (L + 1) ^ m * (x * H F x ^ m / G x) := by ring
        _ ≤ (L + 1) ^ m * (δ / (4 * (L + 1) ^ m)) :=
            mul_le_mul_of_nonneg_left hxG_lt.le (by positivity)
        _ = δ / 4 := by field_simp [(by positivity : 0 < (L + 1) ^ m).ne']
    rw [hsplit, add_div]
    linarith
  -- Lower bound on ∑_{n_lo}^{n_hi} H(n)^m:
  -- ∫_{n_lo}^{n_hi} H^m ≤ (1 + δ/2) * ∑_{n_lo}^{n_hi - 1} H(k)^m ≤ (1 + δ/2) * ∑_{n_lo}^{n_hi} H(n)^m
  have hsum_lower : (1 - δ / 2) / (1 + δ / 2) ≤ (∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m) / G x := by
    have h1 : ∫ u in (n_lo : ℝ)..(n_hi : ℝ), H F u ^ m ≤
        (1 + δ / 2) * (∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m) := by
      have ht := htelescope (n_lo + 1) n_hi (by omega) hn_lo_lt_hi
      simp only [Nat.add_sub_cancel] at ht
      rw [← ht]
      have h2 := Finset.sum_le_sum hcell_hi
      rw [← Finset.mul_sum] at h2
      have hshift_sum : ∑ n ∈ Finset.Icc (n_lo + 1) n_hi, H F ((n - 1 : ℕ) : ℝ) ^ m ≤
          ∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m := by
        have heq : ∑ n ∈ Finset.Icc (n_lo + 1) n_hi, H F ((n - 1 : ℕ) : ℝ) ^ m =
            ∑ k ∈ Finset.Icc n_lo (n_hi - 1), H F (k : ℝ) ^ m := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n _; rfl
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n_hi 1))
          (fun k _ _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) m)
      exact h2.trans (mul_le_mul_of_nonneg_left hshift_sum (by positivity))
    -- Compare ∫_{n_lo}^{n_hi} H^m ≥ G(x) - ∫_x^{L x + 2} H^m - ∫_{r T - 2}^T H^m ≥ (1 - δ / 2) * G(x)
    have hmid_ge : (1 - δ / 2) * G x ≤ ∫ u in (n_lo : ℝ)..(n_hi : ℝ), H F u ^ m := by
      have hx_le_nlo : x ≤ (n_lo : ℝ) := le_trans (le_mul_of_one_le_left hx_pos.le hL) hn_lo_gt.le
      have hnhi_le_T : (n_hi : ℝ) ≤ Tfn x := hn_hi_lt.le.trans (mul_le_of_le_one_left hTx_pos.le hr1)
      have hsplit_G : G x = (∫ u in x..(n_lo : ℝ), H F u ^ m) +
          (∫ u in (n_lo : ℝ)..(n_hi : ℝ), H F u ^ m) +
          (∫ u in (n_hi : ℝ)..(Tfn x), H F u ^ m) := by
        dsimp only [G]
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (n_lo : ℝ) hx_pos.le hx_le_nlo)
          (hH_int (n_lo : ℝ) (n_hi : ℝ) (by positivity) (by exact_mod_cast (by omega : n_lo ≤ n_hi)))
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (n_hi : ℝ) hx_pos.le (hx_le_nlo.trans (by exact_mod_cast (by omega : n_lo ≤ n_hi))))
          (hH_int (n_hi : ℝ) (Tfn x) (by positivity) hnhi_le_T)
        linarith
      have hleft_le : ∫ u in x..(n_lo : ℝ), H F u ^ m ≤ ∫ u in x..(L * x + 2), H F u ^ m := by
        have hs := intervalIntegral.integral_add_adjacent_intervals
          (hH_int x (n_lo : ℝ) hx_pos.le hx_le_nlo) (hH_int (n_lo : ℝ) (L * x + 2) (by positivity) (by linarith))
        have hnn : 0 ≤ ∫ u in (n_lo : ℝ)..(L * x + 2), H F u ^ m :=
          intervalIntegral.integral_nonneg (by linarith) (fun u hu => pow_nonneg (mul_nonneg (le_trans (Nat.cast_nonneg _) hu.1) (hF_nn u)) m)
        linarith
      have hright_le : ∫ u in (n_hi : ℝ)..(Tfn x), H F u ^ m ≤ ∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m := by
        have hlo_pos : 0 ≤ r * Tfn x - 2 := by linarith
        have hs := intervalIntegral.integral_add_adjacent_intervals
          (hH_int (r * Tfn x - 2) (n_hi : ℝ) hlo_pos (by linarith)) (hH_int (n_hi : ℝ) (Tfn x) (by positivity) hnhi_le_T)
        have hnn : 0 ≤ ∫ u in (r * Tfn x - 2)..(n_hi : ℝ), H F u ^ m :=
          intervalIntegral.integral_nonneg (by linarith) (fun u hu => pow_nonneg (mul_nonneg (le_trans hlo_pos hu.1) (hF_nn u)) m)
        linarith
      have hlo_lt : (∫ u in x..(L * x + 2), H F u ^ m) < (δ / 4) * G x := by
        rw [Real.dist_eq, sub_zero] at hlo_ball
        exact (div_lt_iff₀ hGx).mp (abs_lt.mp hlo_ball).2
      have hhi_lt : (∫ u in (r * Tfn x - 2)..(Tfn x), H F u ^ m) < (δ / 4) * G x := by
        rw [Real.dist_eq, sub_zero] at hhi_ball
        exact (div_lt_iff₀ hGx).mp (abs_lt.mp hhi_ball).2
      linarith
    have h1pd : 0 < 1 + δ / 2 := by positivity
    rw [div_le_div_iff₀ h1pd hGx]
    calc (1 - δ / 2) * G x ≤ ∫ u in (n_lo : ℝ)..(n_hi : ℝ), H F u ^ m := hmid_ge
      _ ≤ (1 + δ / 2) * ∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m := h1
      _ = (∑ n ∈ Finset.Icc n_lo n_hi, H F (n : ℝ) ^ m) * (1 + δ / 2) := mul_comm _ _
  rw [hfin_band, Real.dist_eq, abs_lt]
  have h1md_pos : 0 < 1 - δ / 2 := by linarith [min_le_right (ε / 4) (1 / 2)]
  have h1pd_pos : 0 < 1 + δ / 2 := by positivity
  have hupper_eps : (1 - δ / 2)⁻¹ + δ / 4 < 1 + ε := by
    have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
    have hinv : (1 - δ / 2)⁻¹ ≤ 1 + δ := by
      rw [inv_le_iff_one_le_mul₀ h1md_pos]; nlinarith
    linarith
  have hlower_eps : 1 - ε < (1 - δ / 2) / (1 + δ / 2) := by
    have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
    rw [lt_div_iff₀ h1pd_pos]; nlinarith
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 400000 in
/-- Transition-regime (`p = m * (α - 1) = 1`) intermediate band asymptotics (`paper/summation.tex`,
    Subsection 4.2): for a fixed constant `C_band > 0` (independent of `η, L, r`), for every `η > 0`,
    there exist `L₀ ≥ 1` and `0 < r₀ < 1` such that for all `L ≥ L₀` and `0 < r ≤ r₀`, eventually
    `|Sband (L x < n < r T) h x - h^(-α) * F(k * x) * G(x)| ≤ η * F(k * x) * G(x) + C_band * H(T)^m * r`. -/
theorem band_sum_asymp_p_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α h : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hα : 1 < α) (hh : 0 < h)
    (hp1 : (m : ℝ) * (α - 1) = 1)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let G := fun x : ℝ => ∫ u in x..Tfn x, H F u ^ m
    ∃ C_band > 0, ∀ η : ℝ, 0 < η →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
        ∀ L : ℝ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ r₀ →
          ∀ᶠ x in atTop,
            |Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x -
              h ^ (-α) * F ((k : ℝ) * x) * G x| ≤
              η * F ((k : ℝ) * x) * G x + C_band * H F (Tfn x) ^ m * r := by
  intro F Tfn G
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C_u, hC_u_pos, hu_band⟩ := critical_band_uniform hk hα hh (by norm_num : (0 : ℝ) < 4) hQ hF hlight
  obtain ⟨C_2, hC_2_pos, hev_2⟩ := sum_H_pow_div_n_mul_pow_le hk hm hα hQ hF hlight
  obtain ⟨hG_pos, _, _⟩ := p_eq_one_endpoint_littleO hk hm hα hp1 hQ hF hlight
  refine ⟨C_u * C_2, mul_pos hC_u_pos hC_2_pos, fun η hη => ?_⟩
  -- Pick δ_0 small enough so (1 ± δ_0) * (1 ± δ_0) within η / h^(-α)
  set η_rel : ℝ := min (η / (4 * h ^ (-α))) (1 / 4)
  have hη_rel : 0 < η_rel := lt_min (by positivity) (by norm_num)
  have hcont_pow : ContinuousAt (fun t : ℝ => t ^ (-α)) h :=
    Real.continuousAt_rpow_const h (-α) (Or.inl hh.ne')
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := Metric.continuousAt_iff.mp hcont_pow (η_rel * h ^ (-α) / 4) (by positivity)
  set γ : ℝ := min (γ₀ / 2) (h / 2)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_lt_h : γ < h := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hγ_lt_γ0 : γ < γ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Choose η₁ > 0 small enough so η₁ * (k^α + 1) ≤ (η_rel / 4) * h^(-α)
  set η₁ : ℝ := min (η_rel / 4) (η_rel * h ^ (-α) / (4 * ((k : ℝ) ^ α + 1)))
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  obtain ⟨L₀', hL₀'_pos, r₀, hr₀_pos, hr₀_lt1, hev_u⟩ := hu_band γ hγ_pos hγ_lt_h η₁ hη₁
  refine ⟨max L₀' 1, le_max_right _ _, r₀, hr₀_pos, hr₀_lt1, fun L hL r hr hrr₀ => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge : L₀' ≤ L := le_trans (le_max_left _ _) hL
  have hr1 : r ≤ 1 := hrr₀.trans hr₀_lt1.le
  -- Tail ratio asymptotics at k * (h ± γ) * x and k * x
  have hFk_pos : ∀ᶠ x in atTop, 0 < F ((k : ℝ) * x) :=
    ((Tendsto.const_mul_atTop hk_pos tendsto_id).eventually (regularServiceTail_pos hF)).mono fun _ h => h
  have hrat_hi : Tendsto (fun x => F ((k : ℝ) * (h + γ) * x) / F ((k : ℝ) * x)) atTop (𝓝 ((h + γ) ^ (-α))) := by
    have h1 := (regularServiceTail_ratio hF (by linarith : 0 < h + γ)).comp (Tendsto.const_mul_atTop hk_pos tendsto_id)
    refine h1.congr fun x => by
      dsimp only [Function.comp_def, id_eq]
      rw [show (h + γ) * ((k : ℝ) * x) = (k : ℝ) * (h + γ) * x by ring]
  have hrat_lo : Tendsto (fun x => F ((k : ℝ) * (h - γ) * x) / F ((k : ℝ) * x)) atTop (𝓝 ((h - γ) ^ (-α))) := by
    have h1 := (regularServiceTail_ratio hF (by linarith : 0 < h - γ)).comp (Tendsto.const_mul_atTop hk_pos tendsto_id)
    refine h1.congr fun x => by
      dsimp only [Function.comp_def, id_eq]
      rw [show (h - γ) * ((k : ℝ) * x) = (k : ℝ) * (h - γ) * x by ring]
  have hrat_k : Tendsto (fun x => F x / F ((k : ℝ) * x)) atTop (𝓝 ((k : ℝ) ^ α)) := by
    have h1 := (regularServiceTail_ratio hF hk_pos).inv₀ (Real.rpow_pos_of_pos hk_pos (-α)).ne'
    rw [← Real.rpow_neg hk_pos.le, neg_neg] at h1
    exact h1.congr fun x => by rw [inv_div]
  have hF_hi_ev : ∀ᶠ x in atTop, (1 - η_rel) * h ^ (-α) * F ((k : ℝ) * x) ≤ (1 - η₁) * F ((k : ℝ) * (h + γ) * x) := by
    have hγ_bd : |(h + γ) ^ (-α) - h ^ (-α)| < η_rel * h ^ (-α) / 4 := by
      have := hγ₀ (show dist (h + γ) h < γ₀ by simpa [Real.dist_eq, abs_of_pos hγ_pos] using hγ_lt_γ0)
      simpa [Real.dist_eq] using this
    have hlim_gt : (1 - η_rel / 2) * h ^ (-α) < (h + γ) ^ (-α) := by
      have hrew : (1 - η_rel / 2) * h ^ (-α) = h ^ (-α) - η_rel * h ^ (-α) / 2 := by ring
      have hp : 0 < η_rel * h ^ (-α) := mul_pos hη_rel (Real.rpow_pos_of_pos hh (-α))
      linarith [(abs_lt.mp hγ_bd).1, hrew, hp]
    filter_upwards [hrat_hi.eventually (lt_mem_nhds hlim_gt), hFk_pos] with x hx hFkx
    have h1 := (lt_div_iff₀ hFkx).mp hx
    have hη1_le : η₁ ≤ η_rel / 4 := min_le_left _ _
    have hprod : (1 - η_rel) * h ^ (-α) ≤ (1 - η₁) * ((1 - η_rel / 2) * h ^ (-α)) := by
      have hrel_le : η_rel ≤ 1 / 4 := min_le_right _ _
      have hp : 0 < h ^ (-α) := Real.rpow_pos_of_pos hh (-α)
      have hscal : 1 - η_rel ≤ (1 - η₁) * (1 - η_rel / 2) := by nlinarith
      calc (1 - η_rel) * h ^ (-α) ≤ ((1 - η₁) * (1 - η_rel / 2)) * h ^ (-α) :=
            mul_le_mul_of_nonneg_right hscal hp.le
        _ = (1 - η₁) * ((1 - η_rel / 2) * h ^ (-α)) := by ring
    calc (1 - η_rel) * h ^ (-α) * F ((k : ℝ) * x)
        ≤ (1 - η₁) * ((1 - η_rel / 2) * h ^ (-α)) * F ((k : ℝ) * x) :=
          mul_le_mul_of_nonneg_right hprod hFkx.le
      _ = (1 - η₁) * ((1 - η_rel / 2) * h ^ (-α) * F ((k : ℝ) * x)) := by ring
      _ ≤ (1 - η₁) * F ((k : ℝ) * (h + γ) * x) :=
          mul_le_mul_of_nonneg_left h1.le (by
            have h1' : η₁ ≤ η_rel / 4 := min_le_left _ _
            have h2' : η_rel ≤ 1 / 4 := min_le_right _ _
            linarith)
  have hF_lo_ev : ∀ᶠ x in atTop, F ((k : ℝ) * (h - γ) * x) + η₁ * F x ≤ (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) := by
    have hγ_bd : |(h - γ) ^ (-α) - h ^ (-α)| < η_rel * h ^ (-α) / 4 := by
      have := hγ₀ (show dist (h - γ) h < γ₀ by simpa [Real.dist_eq, abs_neg, abs_of_pos hγ_pos] using hγ_lt_γ0)
      simpa [Real.dist_eq] using this
    have hlim_lt : (h - γ) ^ (-α) < (1 + η_rel / 2) * h ^ (-α) := by
      have hrew : (1 + η_rel / 2) * h ^ (-α) = h ^ (-α) + η_rel * h ^ (-α) / 2 := by ring
      have hp : 0 < η_rel * h ^ (-α) := mul_pos hη_rel (Real.rpow_pos_of_pos hh (-α))
      linarith [(abs_lt.mp hγ_bd).2, hrew, hp]
    filter_upwards [hrat_lo.eventually (gt_mem_nhds hlim_lt),
      hrat_k.eventually (gt_mem_nhds (lt_add_one ((k : ℝ) ^ α))), hFk_pos] with x hx1 hx2 hFkx
    have h1 := (div_lt_iff₀ hFkx).mp hx1
    have h2 := (div_lt_iff₀ hFkx).mp hx2
    have hη1_le : η₁ * ((k : ℝ) ^ α + 1) ≤ (η_rel / 4) * h ^ (-α) := by
      have := mul_le_mul_of_nonneg_right (min_le_right (η_rel / 4) (η_rel * h ^ (-α) / (4 * ((k : ℝ) ^ α + 1))))
        (by positivity : 0 ≤ (k : ℝ) ^ α + 1)
      calc η₁ * ((k : ℝ) ^ α + 1) ≤ η_rel * h ^ (-α) / (4 * ((k : ℝ) ^ α + 1)) * ((k : ℝ) ^ α + 1) := this
        _ = (η_rel / 4) * h ^ (-α) := by field_simp [(by positivity : 0 < (k : ℝ) ^ α + 1).ne']
    have hp : 0 < h ^ (-α) := Real.rpow_pos_of_pos hh (-α)
    calc F ((k : ℝ) * (h - γ) * x) + η₁ * F x
        ≤ (1 + η_rel / 2) * h ^ (-α) * F ((k : ℝ) * x) + η₁ * (((k : ℝ) ^ α + 1) * F ((k : ℝ) * x)) :=
          add_le_add h1.le (mul_le_mul_of_nonneg_left h2.le hη₁.le)
      _ = ((1 + η_rel / 2) * h ^ (-α) + η₁ * ((k : ℝ) ^ α + 1)) * F ((k : ℝ) * x) := by ring
      _ ≤ (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) :=
          mul_le_mul_of_nonneg_right (by
            have hrew : (1 + η_rel / 2) * h ^ (-α) + (η_rel / 4) * h ^ (-α) ≤ (1 + η_rel) * h ^ (-α) := by
              nlinarith [hp, hη_rel]
            linarith) hFkx.le
  have hsumG := sum_H_pow_band_div_G_tendsto_one hk hm hα hp1 hL1 hr hr1 hQ hF hlight
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  filter_upwards [hev_u, hev_2 L hL1 r hr hr1, hF_hi_ev, hF_lo_ev,
    hsumG.eventually (Metric.ball_mem_nhds 1 hη_rel), hG_pos, hFk_pos,
    eventually_ge_atTop (1 : ℝ), hT_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with x hu_x h2_x hFhi_x hFlo_x hsumG_x hGx hFkx hx1 hTx_pos
  set N_hi : ℕ := ⌊r * Tfn x⌋₊
  have hfin_eq : ∀ g : ℕ → ℝ,
      (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then g n else 0) =
      ∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then g n else 0 := fun g => by
    refine tsum_eq_sum fun n hn => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩
    apply hn; rw [Finset.mem_Icc]
    have hLx1 : 1 ≤ L * x := one_le_mul_of_one_le_of_one_le hL1 hx1
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith), Nat.le_floor h2.le⟩
  have hS_lo : (1 - η_rel) * h ^ (-α) * F ((k : ℝ) * x) *
        (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) ≤
      Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x := by
    rw [Sband_eq_finset_sum (S := Finset.Icc 1 N_hi) (fun n ⟨h1, h2⟩ => Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith [one_le_mul_of_one_le_of_one_le hL1 hx1]),
        Nat.le_floor h2.le⟩), hfin_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    split_ifs with hcond
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlo_n : L₀' * x ≤ (n : ℝ) := (mul_le_mul_of_nonneg_right hL_ge (by linarith)).trans hcond.1.le
      have hhi_n : (n : ℝ) ≤ r₀ * Tfn x := hcond.2.le.trans (mul_le_mul_of_nonneg_right hrr₀ hTx_pos.le)
      have hcp := (hu_x n hlo_n hhi_n).1
      have hHm_nn : 0 ≤ H F (n : ℝ) ^ m := pow_nonneg (mul_nonneg hn_pos.le (tail_nonneg μ (B 0) _)) m
      calc (1 - η_rel) * h ^ (-α) * F ((k : ℝ) * x) * H F (n : ℝ) ^ m
          = (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) * ((1 - η_rel) * h ^ (-α) * F ((k : ℝ) * x))) := by
              field_simp [hn_pos.ne']
        _ ≤ (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) * ((1 - η₁) * F ((k : ℝ) * (h + γ) * x))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFhi_x hn_pos.le) (div_nonneg hHm_nn hn_pos.le)
        _ = (H F (n : ℝ) ^ m / (n : ℝ)) * ((1 - η₁) * (n : ℝ) * F ((k : ℝ) * (h + γ) * x)) := by ring
        _ ≤ (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x :=
              mul_le_mul_of_nonneg_left hcp (div_nonneg hHm_nn hn_pos.le)
    · simp
  have hS_hi : Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x ≤
      (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) *
        (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) +
      (C_u * C_2) * H F (Tfn x) ^ m * r := by
    rw [Sband_eq_finset_sum (S := Finset.Icc 1 N_hi) (fun n ⟨h1, h2⟩ => Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at h1; linarith [one_le_mul_of_one_le_of_one_le hL1 hx1]),
        Nat.le_floor h2.le⟩), hfin_eq]
    have hpt : ∀ n ∈ Finset.Icc 1 N_hi,
        (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
        (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) * H F (n : ℝ) ^ m else 0) +
        (if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          C_u * ((H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (4 : ℝ)) else 0) := fun n hn => by
      split_ifs with hcond
      · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hlo_n : L₀' * x ≤ (n : ℝ) := (mul_le_mul_of_nonneg_right hL_ge (by linarith)).trans hcond.1.le
        have hhi_n : (n : ℝ) ≤ r₀ * Tfn x := hcond.2.le.trans (mul_le_mul_of_nonneg_right hrr₀ hTx_pos.le)
        have hcp := (hu_x n hlo_n hhi_n).2
        have hHm_nn : 0 ≤ H F (n : ℝ) ^ m := pow_nonneg (mul_nonneg hn_pos.le (tail_nonneg μ (B 0) _)) m
        have hcp2 : critProb μ k n A B h x ≤
            (n : ℝ) * ((1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x)) + C_u * ((n : ℝ) / Tfn x) ^ (4 : ℝ) := by
          calc critProb μ k n A B h x
              ≤ (n : ℝ) * (F ((k : ℝ) * (h - γ) * x) + η₁ * F x) + C_u * ((n : ℝ) / Tfn x) ^ (4 : ℝ) := by linarith
            _ ≤ (n : ℝ) * ((1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x)) + C_u * ((n : ℝ) / Tfn x) ^ (4 : ℝ) := by
                gcongr
        calc (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x
            ≤ (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) * ((1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x)) +
                C_u * ((n : ℝ) / Tfn x) ^ (4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcp2 (div_nonneg hHm_nn hn_pos.le)
          _ = (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) * H F (n : ℝ) ^ m +
              C_u * ((H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (4 : ℝ)) := by field_simp [hn_pos.ne']
      · simp
    have hsplit : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) ≤
        (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) *
          (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) +
        C_u * (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (4 : ℝ) else 0) := by
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      gcongr with n _
      · split_ifs <;> simp
      · split_ifs <;> simp
    have h2_eq : (∑ n ∈ Finset.Icc 1 N_hi, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then
          (H F (n : ℝ) ^ m / (n : ℝ)) * ((n : ℝ) / Tfn x) ^ (4 : ℝ) else 0) ≤
        C_2 * H F (Tfn x) ^ m * r := by
      rw [← hfin_eq]
      have h4 : (m : ℝ) * (α - 1) + 3 = (4 : ℝ) := by linarith
      simpa [h4] using h2_x
    exact hsplit.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left h2_eq hC_u_pos.le).trans_eq (by ring)))
  -- Combine hS_lo, hS_hi with |∑ H(n)^m / G x - 1| < η_rel
  have hsumG_abs : |(∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) / G x - 1| < η_rel := by
    rw [Real.dist_eq] at hsumG_x; exact hsumG_x
  have hsumG_lo : (1 - η_rel) * G x ≤
      (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) := by
    have h1 : 1 - η_rel < (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) / G x := by
      linarith only [(abs_lt.mp hsumG_abs).1]
    exact ((lt_div_iff₀ hGx).mp h1).le
  have hsumG_hi : (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) ≤
      (1 + η_rel) * G x := by
    have h1 : (∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x then H F (n : ℝ) ^ m else 0) / G x < 1 + η_rel := by
      linarith only [(abs_lt.mp hsumG_abs).2]
    exact ((div_lt_iff₀ hGx).mp h1).le
  have hrel_le1 : η_rel ≤ η / (4 * h ^ (-α)) := min_le_left _ _
  have hrel_le2 : η_rel ≤ 1 / 4 := min_le_right _ _
  have hhp : 0 < h ^ (-α) := Real.rpow_pos_of_pos hh (-α)
  have hη_mul : 3 * η_rel * h ^ (-α) ≤ η := by
    have := mul_le_mul_of_nonneg_right hrel_le1 hhp.le
    calc 3 * η_rel * h ^ (-α) = 3 * (η_rel * h ^ (-α)) := by ring
      _ ≤ 3 * (η / (4 * h ^ (-α)) * h ^ (-α)) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = (3 / 4) * η := by field_simp [hhp.ne']
      _ ≤ η := by linarith only [hη]
  have hFG_pos : 0 < F ((k : ℝ) * x) * G x := mul_pos hFkx hGx
  have hC_nn : 0 ≤ C_u * C_2 * H F (Tfn x) ^ m * r := by
    have hHT_nn : 0 ≤ H F (Tfn x) := mul_nonneg hTx_pos.le (tail_nonneg μ (B 0) _)
    positivity
  rw [abs_le]
  constructor
  · have h1 : (1 - η_rel) * (1 - η_rel) * h ^ (-α) * (F ((k : ℝ) * x) * G x) ≤
        Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x := by
      have hc : 0 ≤ (1 - η_rel) * h ^ (-α) * F ((k : ℝ) * x) :=
        mul_nonneg (mul_nonneg (by linarith only [hrel_le2]) hhp.le) hFkx.le
      exact ((mul_le_mul_of_nonneg_left hsumG_lo hc).trans hS_lo).trans_eq' (by ring)
    have h2 : h ^ (-α) - η ≤ (1 - η_rel) * (1 - η_rel) * h ^ (-α) := by
      have hsq : 0 ≤ η_rel * η_rel * h ^ (-α) := mul_nonneg (mul_nonneg hη_rel.le hη_rel.le) hhp.le
      have hpos_t : 0 ≤ η_rel * h ^ (-α) := mul_nonneg hη_rel.le hhp.le
      have hexp : (1 - η_rel) * (1 - η_rel) * h ^ (-α) =
          h ^ (-α) - 2 * η_rel * h ^ (-α) + η_rel * η_rel * h ^ (-α) := by ring
      linarith only [hsq, hpos_t, hexp, hη_mul]
    have h3 := mul_le_mul_of_nonneg_right h2 hFG_pos.le
    have h4 : (h ^ (-α) - η) * (F ((k : ℝ) * x) * G x) =
        h ^ (-α) * F ((k : ℝ) * x) * G x - η * F ((k : ℝ) * x) * G x := by ring
    linarith only [h1, h3, h4, hC_nn]
  · have h1 : Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x ≤
        (1 + η_rel) * (1 + η_rel) * h ^ (-α) * (F ((k : ℝ) * x) * G x) + C_u * C_2 * H F (Tfn x) ^ m * r := by
      have hc : 0 ≤ (1 + η_rel) * h ^ (-α) * F ((k : ℝ) * x) :=
        mul_nonneg (mul_nonneg (by linarith only [hη_rel]) hhp.le) hFkx.le
      exact hS_hi.trans (add_le_add ((mul_le_mul_of_nonneg_left hsumG_hi hc).trans_eq (by ring)) le_rfl)
    have h2 : (1 + η_rel) * (1 + η_rel) * h ^ (-α) ≤ h ^ (-α) + η := by
      have hsq : η_rel * η_rel ≤ η_rel := mul_le_of_le_one_left hη_rel.le (by linarith only [hrel_le2])
      have hsq' : η_rel * η_rel * h ^ (-α) ≤ η_rel * h ^ (-α) := mul_le_mul_of_nonneg_right hsq hhp.le
      have hexp : (1 + η_rel) * (1 + η_rel) * h ^ (-α) =
          h ^ (-α) + 2 * η_rel * h ^ (-α) + η_rel * η_rel * h ^ (-α) := by ring
      linarith only [hsq', hexp, hη_mul]
    have h3 := mul_le_mul_of_nonneg_right h2 hFG_pos.le
    have h4 : (h ^ (-α) + η) * (F ((k : ℝ) * x) * G x) =
        h ^ (-α) * F ((k : ℝ) * x) * G x + η * F ((k : ℝ) * x) * G x := by ring
    linarith only [h1, h3, h4]

end BandBounds

end

#print axioms K_int_zero_eq_criticalMoment
#print axioms critical_age_sum_limit
#print axioms band_sum_upper_p_lt_one
#print axioms band_sum_upper_p_gt_one
#print axioms bounded_band_sum_upper_p_gt_one
#print axioms band_sum_asymp_p_eq_one

end FossHalfLoad
