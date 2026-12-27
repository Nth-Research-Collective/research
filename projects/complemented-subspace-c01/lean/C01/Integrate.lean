import C01.Carrier
set_option linter.all false

/-! # Integrating a family of functionals carried by a countable set

If `T : C(K) → C(K')` and every row `f ↦ (T f)(x)` lies in `ℓ₁(D)`, `D` countable, then `φ ∘ T` lies in
`ℓ₁(D)` for every functional `φ` on `C(K')`. -/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace C01

variable {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] {K' : Type*} [TopologicalSpace K'] [CompactSpace K'] [T2Space K']
  [SecondCountableTopology K']

/-- A continuous function that is `1` at `d` and in `[0,1)` elsewhere. -/
lemma exists_peak (𝕜 : Type*) [RCLike 𝕜] (d : K) : ∃ b : C(K, 𝕜), b d = 1 ∧ (∀ y, ‖b y‖ ≤ 1) ∧ ∀ y ≠ d, ‖b y‖ < 1 := by
  letI := TopologicalSpace.metrizableSpaceMetric K
  have h0 : ∀ y : K, 1 + dist y d ≠ 0 := fun y => by have := dist_nonneg (x := y) (y := d); linarith
  have hc : Continuous fun y : K => ((1 + dist y d)⁻¹ : ℝ) :=
    Continuous.inv₀ (by fun_prop) h0
  have hn : ∀ y : K, ‖(((1 + dist y d)⁻¹ : ℝ) : 𝕜)‖ = (1 + dist y d)⁻¹ := fun y => by
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  refine ⟨⟨fun y => (((1 + dist y d)⁻¹ : ℝ) : 𝕜), RCLike.continuous_ofReal.comp hc⟩, by simp, fun y => ?_, fun y hy => ?_⟩
  · exact (hn y).trans_le (inv_le_one_of_one_le₀ (by linarith [dist_nonneg (x := y) (y := d)]))
  · exact (hn y).trans_lt (inv_lt_one_of_one_lt₀ (by linarith [dist_pos.2 hy]))

/-- Atoms are limits of integrals of powers of a peak function. -/
lemma tendsto_atom {D : Set K} {c : D → 𝕜} (hc : Summable fun d => ‖c d‖) (d : D) {b : C(K, 𝕜)} (h1 : b d = 1)
    (h2 : ∀ y, ‖b y‖ ≤ 1) (h3 : ∀ y ≠ (d : K), ‖b y‖ < 1) :
    Tendsto (fun n : ℕ => ∑' e : D, c e * b e ^ n) atTop (𝓝 (c d)) := by
  classical
  have h4 : ∑' e : D, (if e = d then c d else 0) = c d := tsum_ite_eq d _
  rw [← h4]
  refine tendsto_tsum_of_dominated_convergence hc (fun e => ?_) (Eventually.of_forall fun n e => ?_)
  · by_cases he : e = d
    · subst he; simp [h1]
    · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h3 e fun h => he (Subtype.ext h))).const_mul (c e)
      simpa [he] using this
  · rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h2 _))

theorem comp_mem_ell {D : Set K} (hD : D.Countable) (T : C(K, 𝕜) →L[𝕜] C(K', 𝕜))
    (hT : ∀ x, (delta 𝕜 x).comp T ∈ ell 𝕜 D) (φ : StrongDual 𝕜 C(K', 𝕜)) : φ.comp T ∈ ell 𝕜 D := by
  classical
  have : Countable D := hD
  letI : MeasurableSpace K' := borel K'
  haveI : BorelSpace K' := ⟨rfl⟩
  choose p hp hpT hpn using fun x => exists_coeff (hT x)
  have hpT' : ∀ x f, HasSum (fun d : D => p x d * f d) (T f x) := hpT
  have hb : ∀ x, ∑' d, ‖p x d‖ ≤ ‖T‖ := fun x => (hpn x).trans <| by
    refine ((delta 𝕜 x).opNorm_comp_le T).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_delta_le x)
  -- the atoms are measurable functions of `x`
  have hmeas : ∀ d, Measurable fun x => p x d := by
    intro d
    obtain ⟨b, h1, h2, h3⟩ := exists_peak 𝕜 (d : K)
    refine measurable_of_tendsto_metrizable (f := fun n x => T (b ^ n) x) (fun n => (T (b ^ n)).continuous.measurable) ?_
    rw [tendsto_pi_nhds]
    intro x
    refine (tendsto_atom (hp x) d h1 h2 h3).congr fun n => ?_
    exact (hpT' x (b ^ n)).tsum_eq
  obtain ⟨μ, h, hμ, -, hh, hφ⟩ := exists_density φ
  have hint : ∀ (d : D) (z : 𝕜), Integrable (fun x => p x d * z * h x) μ := by
    intro d z
    refine hh.bdd_mul (c := ‖T‖ * ‖z‖) ((hmeas d).mul_const z).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (((hp x).le_tsum d fun _ _ => norm_nonneg _).trans (hb x)) (norm_nonneg _)
  have hsum : ∀ (w : D → 𝕜) (C : ℝ), (∀ d, ‖w d‖ ≤ C) → Summable fun d : D => ∫ x, ‖p x d * w d * h x‖ ∂μ := by
    intro w C hw
    have hC : ∀ d, 0 ≤ C := fun d => (norm_nonneg _).trans (hw d)
    refine summable_of_sum_le (c := ∫ x, ‖T‖ * |C| * ‖h x‖ ∂μ) (fun d => integral_nonneg fun x => norm_nonneg _) fun F => ?_
    rw [← integral_finsetSum _ fun d _ => (hint d (w d)).norm]
    refine integral_mono (integrable_finsetSum _ fun d _ => (hint d (w d)).norm) (hh.norm.const_mul _) fun x => ?_
    simp only [norm_mul]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ∑ d ∈ F, ‖p x d‖ * ‖w d‖ ≤ ∑ d ∈ F, ‖p x d‖ * |C| :=
          Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ((hw d).trans (le_abs_self C)) (norm_nonneg _)
      _ = (∑ d ∈ F, ‖p x d‖) * |C| := by rw [Finset.sum_mul]
      _ ≤ ‖T‖ * |C| := mul_le_mul_of_nonneg_right
          (((hp x).sum_le_tsum F fun _ _ => norm_nonneg _).trans (hb x)) (abs_nonneg _)
  refine hasSum_mem_ell (x := fun d : D => (d : K)) (c := fun d : D => ∫ x, p x d * h x ∂μ) (fun d => d.2) ?_ fun f => ?_
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (hsum (fun _ => 1) 1 fun _ => by simp)
    simpa using norm_integral_le_integral_norm fun x => p x d * h x
  · have h1 := hasSum_integral_of_summable_integral_norm (fun d => hint d (f d)) (hsum (fun d => f d) ‖f‖ fun d => f.norm_coe_le_norm _)
    have h2 : (φ.comp T) f = ∫ x, ∑' d : D, p x d * f d * h x ∂μ := by
      rw [ContinuousLinearMap.comp_apply, hφ]
      congr 1; funext x
      rw [tsum_mul_right, (hpT' x f).tsum_eq]
    rw [h2]
    refine h1.congr_fun fun d => ?_
    rw [← integral_mul_const]
    congr 1; funext x; ring

end C01
