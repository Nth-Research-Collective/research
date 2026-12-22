import LeeYang.Hurwitz

/-! Integrals that depend on a parameter. -/

open Filter Topology Set Metric MeasureTheory

namespace LeeYang

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- An integral over a compact space depends continuously on parameters. -/
theorem cont_integral {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] (μ : Measure X) [IsFiniteMeasure μ] {F : T → X → ℂ}
    (hF : Continuous fun p : T × X => F p.1 p.2) : Continuous fun t => ∫ x, F t x ∂μ := by
  have := continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ
  simpa using this

/-- An integral over a compact space of entire functions is entire. -/
theorem holo_integral (μ : Measure X) [IsFiniteMeasure μ] {F : ℂ → X → ℂ}
    (hF : Continuous fun p : ℂ × X => F p.1 p.2) (hd : ∀ x, Differentiable ℂ fun z => F z x) :
    Differentiable ℂ fun z => ∫ x, F z x ∂μ := by
  intro z₀
  obtain ⟨K, hK⟩ := ((isCompact_closedBall z₀ 2).prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    hF.continuousOn
  have hint : ∀ z, Integrable (F z) μ := by
    intro z
    have hc : Continuous (F z) := hF.comp (Continuous.prodMk_right z)
    obtain ⟨K', hK'⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable K'
      (Eventually.of_forall fun x => hK' x (mem_univ x))
  have hcz : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  -- measurability of the derivative, as a limit of difference quotients
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun z => F z x) z₀) μ := by
    have hlim : ∀ x, Tendsto (fun n : ℕ => ((1 / ((n : ℂ) + 1))⁻¹) •
        (F (z₀ + 1 / ((n : ℂ) + 1)) x - F z₀ x)) atTop (𝓝 (deriv (fun z => F z x) z₀)) := by
      intro x
      have h1 := (hd x z₀).hasDerivAt.tendsto_slope_zero
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      · have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
        simp [this]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) x => ((1 / ((n : ℂ) + 1))⁻¹) • (F (z₀ + 1 / ((n : ℂ) + 1)) x - F z₀ x))
      (fun n => (((hcz (z₀ + 1 / ((n : ℂ) + 1))).sub (hcz z₀)).const_smul
        ((1 / ((n : ℂ) + 1))⁻¹)).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
    (F := F) (F' := fun z x => deriv (fun z => F z x) z) (x₀ := z₀) (s := ball z₀ 1)
    (bound := fun _ => K) (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hcz z).aestronglyMeasurable) (hint z₀) hmeas
    (Eventually.of_forall fun x z hz => by
      have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := K)
        (f := fun z => F z x) one_pos (hd x).diffContOnCl (fun w hw => hK (w, x) ⟨?_, mem_univ _⟩)
      · simpa using this
      · rw [mem_closedBall]
        have h1 := dist_triangle w z z₀
        rw [mem_sphere.1 hw] at h1
        have h2 := mem_ball.1 hz
        show dist w z₀ ≤ 2
        linarith) (integrable_const K)
    (Eventually.of_forall fun x z _ => (hd x z).hasDerivAt)
  exact h.2.differentiableAt

/-- Differentiation under the integral sign, for entire integrands on a compact space. -/
theorem hasDerivAt_param (μ : Measure X) [IsFiniteMeasure μ] {F F' : ℂ → X → ℂ}
    (hF : Continuous fun p : ℂ × X => F p.1 p.2) (hF' : Continuous fun p : ℂ × X => F' p.1 p.2)
    (hd : ∀ x z, HasDerivAt (fun z => F z x) (F' z x) z) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ x, F z x ∂μ) (∫ x, F' z₀ x ∂μ) z₀ := by
  obtain ⟨K, hK⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    hF'.continuousOn
  have hcz : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  have hint : Integrable (F z₀) μ := by
    obtain ⟨K', hK'⟩ := isCompact_univ.exists_bound_of_continuousOn (hcz z₀).continuousOn
    exact Integrable.of_bound (hcz z₀).aestronglyMeasurable K'
      (Eventually.of_forall fun x => hK' x (mem_univ x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
    (F := F) (F' := F') (x₀ := z₀) (s := ball z₀ 1)
    (bound := fun _ => K) (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hcz z).aestronglyMeasurable) hint
    (hF'.comp (Continuous.prodMk_right z₀)).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => hK (z, x) ⟨ball_subset_closedBall hz, mem_univ _⟩)
    (integrable_const K) (Eventually.of_forall fun x z _ => hd x z)).2

/-- Hurwitz's theorem for a jointly continuous family. -/
theorem hurwitz_param {T : Type*} [TopologicalSpace T] {l : Filter T} [l.NeBot] {t₀ : T}
    (hl : l ≤ 𝓝 t₀) {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {g : T → ℂ → ℂ}
    (hg : Continuous fun p : T × ℂ => g p.1 p.2) (hd : ∀ t, Differentiable ℂ (g t))
    (hz : ∀ᶠ t in l, ∀ z ∈ U, g t z ≠ 0) {z₀ : ℂ} (h₀ : z₀ ∈ U) (hf : g t₀ z₀ = 0) :
    ∀ z ∈ U, g t₀ z = 0 := by
  let G : T → C(ℂ, ℂ) := fun t => ⟨g t, (hd t).continuous⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ hg
  have h1 := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 ((hG.tendsto t₀).mono_left hl)
  exact hurwitz hU hc (h1.tendstoLocallyUniformlyOn (s := U))
    (Eventually.of_forall fun t => (hd t).differentiableOn) hz h₀ hf

end LeeYang
