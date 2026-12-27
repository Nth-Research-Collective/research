import Challenge
set_option linter.all false

/-! # The Riesz representation for real and complex functionals on `C(K)`

Mathlib has the representation of positive functionals. For a bounded functional `φ` on `C(K, 𝕜)` we
build the positive functional `Λ f = sup {‖φ g‖ : |g| ≤ f}`, take its measure `μ`, and extend `φ` to
`L²(μ)`. The result is `φ g = ∫ g h dμ` with an integrable `h`. -/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace C01

variable {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Abs

variable (φ : StrongDual 𝕜 C(K, 𝕜))

/-- The values `‖φ g‖` with `|g| ≤ f`. -/
def absSet (f : C(K, ℝ≥0)) : Set ℝ≥0 := {r | ∃ g : C(K, 𝕜), (∀ x, ‖g x‖₊ ≤ f x) ∧ r = ‖φ g‖₊}

lemma absSet_nonempty (f : C(K, ℝ≥0)) : (absSet φ f).Nonempty := ⟨_, 0, by simp, rfl⟩

lemma absSet_bdd (f : C(K, ℝ≥0)) : BddAbove (absSet φ f) := by
  obtain ⟨M, hM⟩ := (isCompact_range f.continuous).bddAbove
  refine ⟨‖φ‖₊ * M, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine (φ.le_opNNNorm g).trans (mul_le_mul_of_nonneg_left ?_ (zero_le))
  rw [← NNReal.coe_le_coe, coe_nnnorm, ContinuousMap.norm_le _ M.coe_nonneg]
  exact fun x => by exact_mod_cast (hg x).trans (hM ⟨x, rfl⟩)

def absVal (f : C(K, ℝ≥0)) : ℝ≥0 := sSup (absSet φ f)

lemma le_absVal {f : C(K, ℝ≥0)} {g : C(K, 𝕜)} (hg : ∀ x, ‖g x‖₊ ≤ f x) : ‖φ g‖₊ ≤ absVal φ f :=
  le_csSup (absSet_bdd φ f) ⟨g, hg, rfl⟩

/-- Split `g` with `|g| ≤ f₁ + f₂` into parts dominated by `f₁` and `f₂`. -/
lemma exists_split (f₁ f₂ : C(K, ℝ≥0)) (g : C(K, 𝕜)) (hg : ∀ x, ‖g x‖₊ ≤ f₁ x + f₂ x) :
    ∃ g₁ g₂ : C(K, 𝕜), g = g₁ + g₂ ∧ (∀ x, ‖g₁ x‖₊ ≤ f₁ x) ∧ ∀ x, ‖g₂ x‖₊ ≤ f₂ x := by
  have key : ∀ f₁ f₂ : C(K, ℝ≥0), (∀ x, ‖g x‖₊ ≤ f₁ x + f₂ x) →
      ∀ x, ‖(((f₁ x : ℝ) / (f₁ x + f₂ x) : ℝ) : 𝕜) * g x‖ ≤ f₁ x := by
    intro f₁ f₂ hg x
    have h1 : ‖g x‖ ≤ f₁ x + f₂ x := by exact_mod_cast hg x
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    rcases (add_nonneg (f₁ x).coe_nonneg (f₂ x).coe_nonneg).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left h1 (f₁ x).coe_nonneg
  have hcont : ∀ f₁ f₂ : C(K, ℝ≥0), (∀ x, ‖g x‖₊ ≤ f₁ x + f₂ x) →
      Continuous fun x => (((f₁ x : ℝ) / (f₁ x + f₂ x) : ℝ) : 𝕜) * g x := by
    intro f₁ f₂ hg
    have c1 : Continuous fun x => (f₁ x : ℝ) := NNReal.continuous_coe.comp f₁.continuous
    have c2 : Continuous fun x => (f₂ x : ℝ) := NNReal.continuous_coe.comp f₂.continuous
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h0 : (f₁ x : ℝ) + f₂ x = 0
    · have h2 : (f₁ x : ℝ) = 0 := by
        have := (f₁ x).coe_nonneg; have := (f₂ x).coe_nonneg; linarith
      have h3 : (((f₁ x : ℝ) / (f₁ x + f₂ x) : ℝ) : 𝕜) * g x = 0 := by rw [h2]; simp
      rw [ContinuousAt, h3]
      refine squeeze_zero_norm (key f₁ f₂ hg) ?_
      have := c1.tendsto x
      rwa [h2] at this
    · exact ((RCLike.continuous_ofReal.continuousAt).comp
        (c1.continuousAt.div (c1.add c2).continuousAt h0)).mul g.continuous.continuousAt
  have hg' : ∀ x, ‖g x‖₊ ≤ f₂ x + f₁ x := fun x => by rw [add_comm]; exact hg x
  refine ⟨⟨_, hcont f₁ f₂ hg⟩, ⟨_, hcont f₂ f₁ hg'⟩, ?_, fun x => by exact_mod_cast key f₁ f₂ hg x,
    fun x => by exact_mod_cast key f₂ f₁ hg' x⟩
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk]
  rw [← add_mul, ← RCLike.ofReal_add, add_comm (f₂ x : ℝ), ← add_div]
  by_cases h0 : (f₁ x : ℝ) + f₂ x = 0
  · have : ‖g x‖ ≤ 0 := by rw [← h0]; exact_mod_cast hg x
    rw [norm_le_zero_iff.1 this]; simp
  · rw [div_self h0]; simp

lemma exists_phase (z : 𝕜) : ∃ c : 𝕜, ‖c‖ = 1 ∧ c * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have h0 : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    refine ⟨(‖z‖ : 𝕜) / z, by simp [norm_ne_zero_iff.2 hz], by field_simp⟩

lemma absVal_add (f₁ f₂ : C(K, ℝ≥0)) : absVal φ (f₁ + f₂) = absVal φ f₁ + absVal φ f₂ := by
  apply le_antisymm
  · refine csSup_le (absSet_nonempty φ _) ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g₁, g₂, rfl, h1, h2⟩ := exists_split f₁ f₂ g hg
    rw [map_add]
    exact (nnnorm_add_le _ _).trans (add_le_add (le_absVal φ h1) (le_absVal φ h2))
  · have h1 : ∀ r₁ ∈ absSet φ f₁, ∀ r₂ ∈ absSet φ f₂, r₁ + r₂ ≤ absVal φ (f₁ + f₂) := by
      rintro _ ⟨g₁, h1, rfl⟩ _ ⟨g₂, h2, rfl⟩
      obtain ⟨c₁, hc₁, hz₁⟩ := exists_phase (φ g₁)
      obtain ⟨c₂, hc₂, hz₂⟩ := exists_phase (φ g₂)
      have h3 : ‖φ (c₁ • g₁ + c₂ • g₂)‖₊ = ‖φ g₁‖₊ + ‖φ g₂‖₊ := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz₁, hz₂, ← RCLike.ofReal_add]
        ext
        rw [coe_nnnorm, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]; simp
      rw [← h3]
      refine le_absVal φ fun x => ?_
      have n1 : ‖c₁‖₊ = 1 := by ext; simpa using hc₁
      have n2 : ‖c₂‖₊ = 1 := by ext; simpa using hc₂
      calc ‖(c₁ • g₁ + c₂ • g₂) x‖₊ ≤ ‖c₁ * g₁ x‖₊ + ‖c₂ * g₂ x‖₊ := nnnorm_add_le _ _
        _ = ‖g₁ x‖₊ + ‖g₂ x‖₊ := by rw [nnnorm_mul, nnnorm_mul, n1, n2, one_mul, one_mul]
        _ ≤ _ := add_le_add (h1 x) (h2 x)
    rw [absVal, absVal, ← NNReal.coe_le_coe, NNReal.coe_add]
    have h2 : sSup (absSet φ f₁) ≤ absVal φ (f₁ + f₂) - sSup (absSet φ f₂) := by
      refine csSup_le (absSet_nonempty φ _) fun r₁ hr₁ => ?_
      rw [le_tsub_iff_right (csSup_le (absSet_nonempty φ _) fun r₂ hr₂ =>
        le_add_self.trans (h1 r₁ hr₁ r₂ hr₂)), ← le_tsub_iff_left (le_self_add.trans
        (h1 r₁ hr₁ _ (absSet_nonempty φ f₂).some_mem))]
      exact csSup_le (absSet_nonempty φ _) fun r₂ hr₂ => by
        rw [le_tsub_iff_left (le_self_add.trans (h1 r₁ hr₁ r₂ hr₂))]; exact h1 r₁ hr₁ r₂ hr₂
    have h3 : sSup (absSet φ f₂) ≤ absVal φ (f₁ + f₂) := csSup_le (absSet_nonempty φ _) fun r₂ hr₂ =>
      le_add_self.trans (h1 _ (absSet_nonempty φ f₁).some_mem r₂ hr₂)
    rw [le_tsub_iff_right h3] at h2
    exact_mod_cast h2

lemma absVal_smul (c : ℝ≥0) (f : C(K, ℝ≥0)) : absVal φ (c • f) = c * absVal φ f := by
  have key : ∀ (c : ℝ≥0) (f : C(K, ℝ≥0)), c * absVal φ f ≤ absVal φ (c • f) := by
    intro c f
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← le_inv_mul_iff₀ (pos_iff_ne_zero.2 hc)]
    refine csSup_le (absSet_nonempty φ _) ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [le_inv_mul_iff₀ (pos_iff_ne_zero.2 hc)]
    have h1 : c * ‖φ g‖₊ = ‖φ (((c : ℝ) : 𝕜) • g)‖₊ := by
      rw [map_smul, nnnorm_smul]; congr 1; ext; simp
    rw [h1]
    refine le_absVal φ fun x => ?_
    have h2 : ‖((c : ℝ) : 𝕜)‖₊ = c := by ext; simp
    calc ‖(((c : ℝ) : 𝕜) • g) x‖₊ = c * ‖g x‖₊ := by
          rw [ContinuousMap.smul_apply, nnnorm_smul, h2]
      _ ≤ (c • f) x := mul_le_mul_of_nonneg_left (hg x) (zero_le (a := c))
  refine le_antisymm ?_ (key c f)
  rcases eq_or_ne c 0 with rfl | hc
  · refine csSup_le (absSet_nonempty φ _) ?_
    rintro _ ⟨g, hg, rfl⟩
    have : g = 0 := by ext x; have := hg x; simpa using this
    simp [this]
  · have h1 := key c⁻¹ (c • f)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    rwa [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc)] at h1

/-- The absolute value of `φ` as a linear functional on the cone. -/
def absLin [T2Space K] : CompactlySupportedContinuousMap K ℝ≥0 →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := absVal φ f.toContinuousMap
  map_add' f g := absVal_add φ _ _
  map_smul' c f := absVal_smul φ c _

end Abs

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- A finite regular measure that dominates `φ`. -/
lemma exists_dominating (φ : StrongDual 𝕜 C(K, 𝕜)) : ∃ μ : Measure K, IsFiniteMeasure μ ∧ μ.Regular ∧
    ∀ g : C(K, 𝕜), ‖φ g‖ ≤ ∫ x, ‖g x‖ ∂μ := by
  refine ⟨NNRealRMK.rieszMeasure (absLin φ), ⟨isCompact_univ.measure_lt_top⟩, inferInstance, fun g => ?_⟩
  set f : C(K, ℝ≥0) := ⟨fun x => ‖g x‖₊, by fun_prop⟩
  have h1 := NNRealRMK.integral_rieszMeasure (absLin φ) (CompactlySupportedContinuousMap.continuousMapEquiv f)
  have h2 : ‖φ g‖₊ ≤ absVal φ f := le_absVal φ fun x => le_rfl
  calc ‖φ g‖ ≤ absVal φ f := by exact_mod_cast h2
    _ = ∫ x, ((CompactlySupportedContinuousMap.continuousMapEquiv f) x : ℝ) ∂NNRealRMK.rieszMeasure (absLin φ) := h1.symm
    _ = _ := rfl

/-- Riesz representation: `φ g = ∫ g h dμ` with a finite regular `μ` and an integrable `h`. -/
theorem exists_density (φ : StrongDual 𝕜 C(K, 𝕜)) : ∃ (μ : Measure K) (h : K → 𝕜), IsFiniteMeasure μ ∧
    μ.Regular ∧ Integrable h μ ∧ ∀ g : C(K, 𝕜), φ g = ∫ x, g x * h x ∂μ := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_dominating φ
  set T := ContinuousMap.toLp (E := 𝕜) 2 μ 𝕜 with hT
  have hd : DenseRange T := ContinuousMap.toLp_denseRange 𝕜 μ 𝕜 (by norm_num)
  have hb : ∀ g, ‖φ g‖ ≤ (μ.real univ) ^ (1 / 2 : ℝ) * ‖T g‖ := by
    intro g
    refine (h3 g).trans ?_
    have hg : MemLp (g : K → 𝕜) 2 μ := (Lp.memLp (T g)).ae_eq (ContinuousMap.coeFn_toLp μ g)
    have h4 := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun _ : K => (1 : ℝ)) (g := fun x => ‖g x‖)
      (p := 2) (q := 2) (by constructor <;> norm_num) (by simpa using memLp_const (1 : ℝ)) (by simpa using hg.norm)
    have h5 : ‖T g‖ = (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ g),
        hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      simp
    rw [h5]
    simpa using h4
  set F : StrongDual 𝕜 (Lp 𝕜 2 μ) := (φ : C(K, 𝕜) →ₗ[𝕜] 𝕜).extendOfNorm (T : C(K, 𝕜) →ₗ[𝕜] Lp 𝕜 2 μ)
  have hF : ∀ g, F (T g) = φ g := fun g => LinearMap.extendOfNorm_eq hd ⟨_, hb⟩ g
  set y := (InnerProductSpace.toDual 𝕜 (Lp 𝕜 2 μ)).symm F
  have hy : ∀ z, F z = inner 𝕜 y z := fun z => by simp [y]
  refine ⟨μ, fun x => (starRingEnd 𝕜) (y x), h1, h2, ?_, fun g => ?_⟩
  · have : Integrable (y : K → 𝕜) μ := (Lp.memLp y).integrable (by norm_num)
    refine ⟨RCLike.continuous_conj.comp_aestronglyMeasurable this.1, ?_⟩
    exact this.2.mono (Eventually.of_forall fun x => by simp)
  · rw [← hF g, hy, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ g] with x hx
    rw [hT, hx, RCLike.inner_apply]

end C01
