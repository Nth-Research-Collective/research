import C01.Riesz
set_option linter.all false

/-! # Functionals carried by a countable set

For a compact metrizable space `K` and a countable set `D` we show that `CarriedBy D φ` holds if and
only if `φ` lies in the closed span of the point evaluations at the points of `D`. This is the space
`ℓ₁(D)` of the paper. We also integrate a family of such functionals. -/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace C01

variable {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The point evaluation at `x`. -/
def delta (𝕜 : Type*) [RCLike 𝕜] (x : K) : StrongDual 𝕜 C(K, 𝕜) := ContinuousMap.evalCLM 𝕜 x

@[simp] lemma delta_apply (x : K) (f : C(K, 𝕜)) : delta 𝕜 x f = f x := rfl

lemma norm_delta_le (x : K) : ‖delta 𝕜 x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, delta_apply]; exact f.norm_coe_le_norm x

/-- `ℓ₁(D)` as the closed span of point evaluations. -/
def ell (𝕜 : Type*) [RCLike 𝕜] (D : Set K) : Submodule 𝕜 (StrongDual 𝕜 C(K, 𝕜)) :=
  (Submodule.span 𝕜 (delta 𝕜 '' D)).topologicalClosure

lemma delta_mem {D : Set K} {x : K} (hx : x ∈ D) : delta 𝕜 x ∈ ell 𝕜 D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma isClosed_ell (D : Set K) : IsClosed (ell 𝕜 D : Set (StrongDual 𝕜 C(K, 𝕜))) :=
  Submodule.isClosed_topologicalClosure _

lemma ell_mono {D D' : Set K} (h : D ⊆ D') : ell 𝕜 D ≤ ell 𝕜 D' :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono h))

/-- A continuous linear map of duals that maps the point evaluations of `D` into a closed subspace maps
all of `ℓ₁(D)` into it. -/
lemma map_ell_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {D : Set K}
    (T : StrongDual 𝕜 C(K, 𝕜) →L[𝕜] F) {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    (h : ∀ x ∈ D, T (delta 𝕜 x) ∈ S) {φ : StrongDual 𝕜 C(K, 𝕜)} (hφ : φ ∈ ell 𝕜 D) : T φ ∈ S := by
  have h1 : Submodule.span 𝕜 (delta 𝕜 '' D) ≤ S.comap (T : StrongDual 𝕜 C(K, 𝕜) →ₗ[𝕜] F) := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact h x hx
  exact Submodule.topologicalClosure_minimal _ h1 (hS.preimage T.continuous) hφ

lemma isSeparable_ell {D : Set K} (hD : D.Countable) :
    TopologicalSpace.IsSeparable (ell 𝕜 D : Set (StrongDual 𝕜 C(K, 𝕜))) := by
  rw [ell, Submodule.topologicalClosure_coe]
  exact ((hD.image _).isSeparable.span (R := 𝕜)).closure

/-- A summable combination of point evaluations. -/
lemma hasSum_mem_ell {D : Set K} {ι : Type*} {x : ι → K} (hx : ∀ i, x i ∈ D) {c : ι → 𝕜}
    (hc : Summable fun i => ‖c i‖) {φ : StrongDual 𝕜 C(K, 𝕜)}
    (hφ : ∀ f : C(K, 𝕜), HasSum (fun i => c i * f (x i)) (φ f)) : φ ∈ ell 𝕜 D := by
  have h1 : Summable fun i => c i • delta 𝕜 (x i) := by
    refine Summable.of_norm_bounded hc fun i => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_delta_le _)
  have h2 : φ = ∑' i, c i • delta 𝕜 (x i) := by
    ext f
    have := (ContinuousLinearMap.apply 𝕜 𝕜 f).hasSum h1.hasSum
    exact (hφ f).unique (by simpa using this)
  rw [h2]
  refine (isClosed_ell D).mem_of_tendsto h1.hasSum (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (delta_mem (hx i))

section Isometry

variable [T2Space K]

/-- A continuous function of norm at most one with given values of modulus at most one on a finite set. -/
lemma exists_interp {ι : Type*} (F : Finset ι) {x : ι → K} (hx : Function.Injective x) (z : ι → 𝕜)
    (hz : ∀ i, ‖z i‖ ≤ 1) : ∃ f : C(K, 𝕜), (∀ y, ‖f y‖ ≤ 1) ∧ ∀ i ∈ F, f (x i) = z i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun y => by simp, fun i => hι.elim i⟩
  have hfin : (x '' (F : Set ι)).Finite := F.finite_toSet.image x
  have : Finite (x '' (F : Set ι)) := hfin
  let g : C(x '' (F : Set ι), 𝕜) :=
    ⟨fun y => z (Function.invFun x y), continuous_of_discreteTopology⟩
  obtain ⟨f, hf, hfg⟩ := ContinuousMap.exists_forall_mem_restrict_eq hfin.isClosed g
    (t := Metric.closedBall (0 : 𝕜) 1) (fun y => mem_closedBall_zero_iff.2 (hz _))
  refine ⟨f, fun y => by simpa using hf y, fun i hi => ?_⟩
  have h1 := DFunLike.congr_fun hfg ⟨x i, i, hi, rfl⟩
  refine h1.trans ?_
  change z (Function.invFun x (x i)) = z i
  rw [Function.leftInverse_invFun hx i]

/-- The norm of a combination of distinct point evaluations is the `ℓ₁` norm of its coefficients. -/
lemma tsum_norm_le {ι : Type*} {x : ι → K} (hx : Function.Injective x) {c : ι → 𝕜}
    (hc : Summable fun i => ‖c i‖) {φ : StrongDual 𝕜 C(K, 𝕜)}
    (hφ : ∀ f : C(K, 𝕜), HasSum (fun i => c i * f (x i)) (φ f)) : ∑' i, ‖c i‖ ≤ ‖φ‖ := by
  classical
  choose z hz1 hz using fun i => exists_phase (c i)
  have key : ∀ F : Finset ι, 2 * ∑ i ∈ F, ‖c i‖ - ∑' i, ‖c i‖ ≤ ‖φ‖ := by
    intro F
    obtain ⟨f, hf1, hf⟩ := exists_interp F hx z fun i => (hz1 i).le
    have h1 : ‖φ f‖ ≤ ‖φ‖ := by
      refine (φ.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      exact (ContinuousMap.norm_le _ zero_le_one).2 hf1
    -- compare `φ f` with the sum over `F`
    have h2 : HasSum (fun i => c i * f (x i) - if i ∈ F then (‖c i‖ : 𝕜) else 0)
        (φ f - ∑ i ∈ F, (‖c i‖ : 𝕜)) := by
      refine (hφ f).sub ?_
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
        (f := fun i => if i ∈ F then (‖c i‖ : 𝕜) else 0) (s := F)
        (fun i hi => by simp [hi])
      rwa [Finset.sum_congr rfl (fun i hi => by simp [hi] : ∀ i ∈ F, _ = (‖c i‖ : 𝕜))] at this
    have h3 : HasSum (fun i => ‖c i‖ - if i ∈ F then ‖c i‖ else 0) (∑' i, ‖c i‖ - ∑ i ∈ F, ‖c i‖) := by
      refine hc.hasSum.sub ?_
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
        (f := fun i => if i ∈ F then ‖c i‖ else 0) (s := F)
        (fun i hi => by simp [hi])
      rwa [Finset.sum_congr rfl (fun i hi => by simp [hi] : ∀ i ∈ F, _ = ‖c i‖)] at this
    have h4 : ‖φ f - ∑ i ∈ F, (‖c i‖ : 𝕜)‖ ≤ ∑' i, ‖c i‖ - ∑ i ∈ F, ‖c i‖ := by
      refine h2.norm_le_of_bounded h3 fun i => ?_
      by_cases hi : i ∈ F
      · simp [hi, hf i hi, mul_comm (c i), hz i]
      · simp only [hi, if_false, sub_zero, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hf1 _)
    have h5 : ‖∑ i ∈ F, (‖c i‖ : 𝕜)‖ = ∑ i ∈ F, ‖c i‖ := by
      rw [← RCLike.ofReal_sum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    have h6 := norm_sub_norm_le (∑ i ∈ F, (‖c i‖ : 𝕜)) (φ f)
    rw [norm_sub_rev, h5] at h6
    linarith
  have h7 : Tendsto (fun F : Finset ι => 2 * ∑ i ∈ F, ‖c i‖ - ∑' i, ‖c i‖) atTop
      (𝓝 (2 * ∑' i, ‖c i‖ - ∑' i, ‖c i‖)) := (hc.hasSum.const_mul 2 |>.sub_const _).congr fun F => by
        rw [Finset.mul_sum]
  have h8 := le_of_tendsto h7 (Eventually.of_forall key)
  linarith

/-- The functional with coefficients `c ∈ ℓ₁(D)`. -/
def ofLp (𝕜 : Type*) [RCLike 𝕜] (D : Set K) : lp (fun _ : D => 𝕜) 1 →ₗ[𝕜] StrongDual 𝕜 C(K, 𝕜) where
  toFun c := ∑' d : D, c d • delta 𝕜 (d : K)
  map_add' c c' := by
    have h (c : lp (fun _ : D => 𝕜) 1) : Summable fun d : D => c d • delta 𝕜 (d : K) :=
      Summable.of_norm_bounded (by simpa using (lp.memℓp c).summable (by simp)) fun d => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_delta_le _)
    rw [← (h c).tsum_add (h c')]
    exact tsum_congr fun d => by rw [lp.coeFn_add, Pi.add_apply]; exact add_smul (R := 𝕜) (c d) (c' d) (delta 𝕜 (d : K))
  map_smul' a c := by
    rw [RingHom.id_apply, ← tsum_const_smul'']
    exact tsum_congr fun d => by simp [mul_smul]

lemma summable_lp {D : Set K} (c : lp (fun _ : D => 𝕜) 1) : Summable fun d : D => ‖c d‖ := by
  simpa using (lp.memℓp c).summable (by simp)

lemma ofLp_hasSum {D : Set K} (c : lp (fun _ : D => 𝕜) 1) (f : C(K, 𝕜)) :
    HasSum (fun d : D => c d * f d) (ofLp 𝕜 D c f) := by
  have h : Summable fun d : D => c d • delta 𝕜 (d : K) :=
    Summable.of_norm_bounded (summable_lp c) fun d => by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_delta_le _)
  have := (ContinuousLinearMap.apply 𝕜 𝕜 f).hasSum h.hasSum
  exact this

lemma norm_ofLp {D : Set K} (c : lp (fun _ : D => 𝕜) 1) : ‖ofLp 𝕜 D c‖ = ‖c‖ := by
  have h0 : ‖c‖ = ∑' d, ‖c d‖ := by
    have := lp.norm_eq_tsum_rpow (p := 1) (by simp) c
    simpa using this
  refine le_antisymm ?_ ?_
  · rw [h0]
    refine tsum_of_norm_bounded (summable_lp c).hasSum fun d => ?_
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_delta_le _)
  · rw [h0]
    exact tsum_norm_le Subtype.val_injective (summable_lp c) (ofLp_hasSum c)

/-- Elements of the closed span of point evaluations are summable combinations. -/
lemma exists_coeff {D : Set K} {φ : StrongDual 𝕜 C(K, 𝕜)} (hφ : φ ∈ ell 𝕜 D) :
    ∃ c : D → 𝕜, (Summable fun d => ‖c d‖) ∧ (∀ f : C(K, 𝕜), HasSum (fun d : D => c d * f d) (φ f)) ∧
      ∑' d, ‖c d‖ ≤ ‖φ‖ := by
  classical
  let U : lp (fun _ : D => 𝕜) 1 →ₗᵢ[𝕜] StrongDual 𝕜 C(K, 𝕜) := ⟨ofLp 𝕜 D, norm_ofLp⟩
  have h1 : IsClosed (U.toLinearMap.range : Set (StrongDual 𝕜 C(K, 𝕜))) := by
    rw [LinearMap.coe_range]; exact U.isometry.isUniformInducing.isComplete_range.isClosed
  have h2 : ell 𝕜 D ≤ U.toLinearMap.range := by
    refine Submodule.topologicalClosure_minimal _ ?_ h1
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨lp.single 1 ⟨x, hx⟩ 1, ?_⟩
    ext f
    refine (ofLp_hasSum _ f).unique ?_
    have := hasSum_ite_eq (⟨x, hx⟩ : D) (f x)
    refine this.congr_fun ?_
    intro d
    by_cases hd : d = ⟨x, hx⟩
    · subst hd; simp
    · simp [hd, lp.single_apply, Pi.single_apply]
  obtain ⟨c, rfl⟩ := h2 hφ
  exact ⟨c, summable_lp c, ofLp_hasSum c, tsum_norm_le Subtype.val_injective (summable_lp c) (ofLp_hasSum c)⟩

end Isometry

section Measure

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

lemma integrable_cont [SecondCountableTopology K] (g : C(K, 𝕜)) (μ : Measure K) [IsFiniteMeasure μ] :
    Integrable g μ :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)

lemma withDensity_enorm_eq (μ : Measure K) (h : K → 𝕜) :
    (μ.withDensity fun x => ‖h x‖ₑ) = μ.withDensity fun x => ((‖h x‖₊ : ℝ≥0) : ℝ≥0∞) := rfl

lemma integrable_mul_of_variation {μ : Measure K} {h : K → 𝕜} (hh : Integrable h μ) {g : K → 𝕜}
    (hg : Integrable g (μ.withDensity fun x => ‖h x‖ₑ)) : Integrable (fun x => g x * h x) μ := by
  have hm : AEMeasurable (fun x => ‖h x‖₊) μ := hh.aestronglyMeasurable.nnnorm.aemeasurable
  rw [withDensity_enorm_eq, integrable_withDensity_iff_integrable_smul₀ hm] at hg
  -- `g h = (‖h‖ g) (h / ‖h‖)`
  have h1 : (fun x => g x * h x) = fun x => (‖h x‖₊ • g x) * ((‖h x‖ : 𝕜)⁻¹ * h x) := by
    funext x
    rcases eq_or_ne (h x) 0 with h0 | h0
    · simp [h0]
    · have : (‖h x‖ : 𝕜) ≠ 0 := by simpa using h0
      rw [NNReal.smul_def, RCLike.real_smul_eq_coe_mul, coe_nnnorm]
      field_simp
  rw [h1]
  refine hg.mul_bdd (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · have h2 : AEMeasurable h μ := hh.aestronglyMeasurable.aemeasurable
    exact (((RCLike.measurable_ofReal.comp_aemeasurable h2.norm).inv).mul h2).aestronglyMeasurable
  · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_mul_le_one

lemma norm_integral_mul_le {μ : Measure K} {h : K → 𝕜} (hh : Integrable h μ) (g : K → 𝕜) :
    ‖∫ x, g x * h x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂(μ.withDensity fun x => ‖h x‖ₑ) := by
  have hm : AEMeasurable (fun x => ‖h x‖₊) μ := hh.aestronglyMeasurable.nnnorm.aemeasurable
  rw [withDensity_enorm_eq, integral_withDensity_eq_integral_smul₀ hm]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp [NNReal.smul_def, mul_comm]

/-- The integral against a measure with density. -/
lemma integral_withDensityᵥ_mul {μ : Measure K} [IsFiniteMeasure μ] {h : K → 𝕜} (hh : Integrable h μ)
    {g : K → 𝕜} (hg : Integrable g (μ.withDensityᵥ h).variation) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ.withDensityᵥ h] = ∫ x, g x * h x ∂μ := by
  have hv : (μ.withDensityᵥ h).variation = μ.withDensity fun x => ‖h x‖ₑ := Measure.variation_withDensityᵥ hh
  have hfin : IsFiniteMeasure (μ.withDensityᵥ h).variation := by
    rw [hv]; exact isFiniteMeasure_withDensity hh.2.ne
  have hiff : ∀ {g : K → 𝕜}, Integrable g (μ.withDensityᵥ h).variation → Integrable (fun x => g x * h x) μ :=
    fun hg => integrable_mul_of_variation hh (hv ▸ hg)
  have hnorm : ∀ g : K → 𝕜, ‖∫ x, g x * h x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂(μ.withDensityᵥ h).variation := by
    intro g; rw [hv]; exact norm_integral_mul_le hh g
  revert g
  refine Integrable.induction _ ?_ ?_ ?_ ?_
  · intro c s hs _
    rw [VectorMeasure.integral_indicator_const _ hs, withDensityᵥ_apply hh hs, ← integral_indicator hs]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_const_mul]
    congr 1; funext x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f g _ hf hg h1 h2
    rw [VectorMeasure.integral_add hf hg, h1, h2, ← integral_add (hiff hf) (hiff hg)]
    congr 1; funext x; simp [add_mul]
  · refine isClosed_eq VectorMeasure.continuous_integral ?_
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← integral_sub (hiff (L1.integrable_coeFn f))
      (hiff (L1.integrable_coeFn g)), L1.norm_eq_integral_norm]
    have h3 : ∫ x, ‖(f - g : K →₁[(μ.withDensityᵥ h).variation] 𝕜) x‖ ∂(μ.withDensityᵥ h).variation
        = ∫ x, ‖f x - g x‖ ∂(μ.withDensityᵥ h).variation := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f g] with x hx
      rw [hx]; rfl
    rw [h3]
    refine le_trans (le_of_eq ?_) (hnorm fun x => f x - g x)
    simp only [sub_mul]
  · intro f g hfg hf h1
    rw [← VectorMeasure.integral_congr_ae hfg, h1]
    rw [hv, withDensity_enorm_eq] at hfg
    have hm : AEMeasurable (fun x => ((‖h x‖₊ : ℝ≥0) : ℝ≥0∞)) μ :=
      hh.aestronglyMeasurable.nnnorm.aemeasurable.coe_nnreal_ennreal
    have h4 := (ae_withDensity_iff' hm).1 hfg
    refine integral_congr_ae ?_
    filter_upwards [h4] with x hx
    rcases eq_or_ne (h x) 0 with h0 | h0
    · simp [h0]
    · rw [hx (by simpa using h0)]

variable [SecondCountableTopology K]

/-- A functional with a density is represented by the corresponding vector measure. -/
lemma represents_withDensityᵥ {μ : Measure K} [IsFiniteMeasure μ] {h : K → 𝕜} (hh : Integrable h μ)
    {φ : StrongDual 𝕜 C(K, 𝕜)} (hφ : ∀ f : C(K, 𝕜), φ f = ∫ x, f x * h x ∂μ) :
    Represents (μ.withDensityᵥ h) φ := by
  have hv : (μ.withDensityᵥ h).variation = μ.withDensity fun x => ‖h x‖ₑ := Measure.variation_withDensityᵥ hh
  have hfin : IsFiniteMeasure (μ.withDensityᵥ h).variation := by
    rw [hv]; exact isFiniteMeasure_withDensity hh.2.ne
  letI := TopologicalSpace.metrizableSpaceMetric K
  refine ⟨hfin, inferInstance, fun f => ?_⟩
  rw [hφ, integral_withDensityᵥ_mul hh (integrable_cont f _)]

/-- Riesz representation: every functional on `C(K)` is given by a finite regular measure. -/
theorem exists_represents (φ : StrongDual 𝕜 C(K, 𝕜)) : ∃ ν : VectorMeasure K 𝕜, Represents ν φ := by
  obtain ⟨μ, h, hμ, -, hh, hφ⟩ := exists_density φ
  exact ⟨_, represents_withDensityᵥ hh hφ⟩

lemma carriedBy_of_mem_ell' {D : Set K} (hD : D.Countable) {φ : StrongDual 𝕜 C(K, 𝕜)} (hφ : φ ∈ ell 𝕜 D) :
    ∃ ν : VectorMeasure K 𝕜, Represents ν φ ∧ ν.variation Dᶜ = 0 := by
  classical
  obtain ⟨c, hc, hf, -⟩ := exists_coeff hφ
  have : Countable D := hD
  let m : D → Measure K := fun d => ‖c d‖₊ • Measure.dirac (d : K)
  let μ := Measure.sum m
  let h : K → 𝕜 := fun x => if hx : x ∈ D then (‖c ⟨x, hx⟩‖ : 𝕜)⁻¹ * c ⟨x, hx⟩ else 0
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [m, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), ENNReal.smul_def, smul_eq_mul, mul_one]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 (by simpa using hc))).lt_top⟩
  have hm : ∀ g : K → 𝕜, AEStronglyMeasurable g μ := fun g =>
    aestronglyMeasurable_sum_measure_iff.2 fun d => aestronglyMeasurable_dirac.smul_measure _
  have hle : ∀ x, ‖h x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ D
    · simp only [h, hx, dif_pos, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm]
      exact inv_mul_le_one
    · simp [h, hx]
  have hh : Integrable h μ := Integrable.of_bound (hm h) 1 (Eventually.of_forall hle)
  have hφ' : ∀ f : C(K, 𝕜), φ f = ∫ x, f x * h x ∂μ := by
    intro f
    have h1 : Integrable (fun x => f x * h x) μ :=
      Integrable.of_bound (hm _) ‖f‖ (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hle x)).trans (f.norm_coe_le_norm x))
    refine (hf f).unique ((hasSum_integral_measure h1).congr_fun fun d => ?_)
    simp only [m]
    rw [integral_smul_nnreal_measure, integral_dirac]
    rcases eq_or_ne (c d) 0 with h0 | h0
    · simp [h0]
    · have h2 : (‖c d‖ : 𝕜) ≠ 0 := by simpa using h0
      simp only [h, d.2, dif_pos, Subtype.coe_eta]
      rw [NNReal.smul_def, RCLike.real_smul_eq_coe_mul, coe_nnnorm]
      field_simp
  refine ⟨μ.withDensityᵥ h, represents_withDensityᵥ hh hφ', ?_⟩
  rw [Measure.variation_withDensityᵥ hh]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.sum_apply _ hD.measurableSet.compl, ENNReal.tsum_eq_zero]
  intro d
  simp [m]

lemma mem_ell_of_carriedBy' {D : Set K} (hD : D.Countable) {φ : StrongDual 𝕜 C(K, 𝕜)} {ν : VectorMeasure K 𝕜}
    (hν : Represents ν φ) (h0 : ν.variation Dᶜ = 0) : φ ∈ ell 𝕜 D := by
  have : Countable D := hD
  have hfin := hν.1
  have hU : (⋃ d : D, ({(d : K)} : Set K)) = D := by ext x; simp
  have hdis : Pairwise (Function.onFun Disjoint fun d : D => ({(d : K)} : Set K)) := by
    intro a b hab
    simpa [Function.onFun] using fun h => hab (Subtype.ext h)
  refine hasSum_mem_ell (x := fun d : D => (d : K)) (c := fun d : D => ν {(d : K)}) (fun d => d.2) ?_ fun f => ?_
  · have h1 : ∑' d : D, ν.variation {(d : K)} = ν.variation D := by
      rw [← measure_iUnion hdis fun d => measurableSet_singleton _, hU]
    have h2 : ∑' d : D, ‖ν {(d : K)}‖ₑ ≠ ⊤ :=
      ((ENNReal.tsum_le_tsum fun d => ν.enorm_measure_le_variation _).trans_lt
        (h1 ▸ measure_lt_top _ _)).ne
    simpa using NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h2)
  · have hint : ν.Integrable f := integrable_cont f _
    have h1 := VectorMeasure.hasSum_setIntegral_iUnion (B := ContinuousLinearMap.mul ℝ 𝕜) (μ := ν) (f := f)
      (fun d : D => measurableSet_singleton (d : K)) hdis hint.integrableOn
    rw [hU, VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero hD.measurableSet, ← hν.2.2] at h1
    · refine h1.congr_fun fun d => ?_
      rw [VectorMeasure.integral_singleton]
      simp [mul_comm]
    · have : ∀ᵐ x ∂ν.variation, x ∈ D := h0
      filter_upwards [this] with x hx h'
      exact absurd hx h'

end Measure

/-- The paper's `φ ∈ ℓ₁(D)` for a countable set `D`: closed span of point evaluations. -/
theorem carriedBy_iff [T2Space K] [SecondCountableTopology K] {D : Set K} (hD : D.Countable)
    {φ : StrongDual 𝕜 C(K, 𝕜)} : CarriedBy D φ ↔ φ ∈ ell 𝕜 D := by
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  constructor
  · rintro ⟨ν, hν, h0⟩
    exact mem_ell_of_carriedBy' hD hν h0
  · exact fun h => carriedBy_of_mem_ell' hD h

end C01
