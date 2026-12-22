import Mathlib

/-! Hurwitz's theorem in one variable, for locally uniform limits. -/

open Filter Topology Set Metric

namespace LeeYang

theorem hurwitz {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F f l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hz : ∀ᶠ i in l, ∀ z ∈ U, F i z ≠ 0)
    {z₀ : ℂ} (h₀ : z₀ ∈ U) (hf : f z₀ = 0) : ∀ z ∈ U, f z = 0 := by
  have hfd : DifferentiableOn ℂ f U := hF.differentiableOn hd hU
  have han : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  rcases (han z₀ h₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact fun z hz' => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h₀ h hz'
  exfalso
  -- a small circle on which `f` does not vanish
  obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhdsWithin_iff.1 h
  obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.1 hU z₀ h₀
  set r := min r1 r2 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrlt : r < min r1 r2 := half_lt_self (by positivity)
  have hsub : closedBall z₀ r ⊆ U :=
    (closedBall_subset_ball (hrlt.trans_le (min_le_right _ _))).trans hb2
  have hne : ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
    intro z hz'
    refine hb1 ⟨?_, ?_⟩
    · rw [mem_ball, mem_sphere.1 hz']; exact hrlt.trans_le (min_le_left _ _)
    · intro h; rw [h, mem_sphere, dist_self] at hz'; exact hr0.ne hz'
  have hcf : ContinuousOn (fun z => ‖f z‖) (sphere z₀ r) :=
    (hfd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr0.le) hcf
  set c := ‖f w‖ with hcdef
  have hc0 : 0 < c := norm_pos_iff.2 (hne w hw)
  have hunif : TendstoUniformlyOn F f l (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hF _ hsub (isCompact_closedBall _ _)
  have h1 := Metric.tendstoUniformlyOn_iff.1 hunif (c / 2) (by positivity)
  obtain ⟨i, hi1, hi2, hi3⟩ := (h1.and (hd.and hz)).exists
  -- maximum modulus for `1 / F i`
  have hinv : DiffContOnCl ℂ (fun z => (F i z)⁻¹) (ball z₀ r) := by
    have h4 : DifferentiableOn ℂ (fun z => (F i z)⁻¹) (closedBall z₀ r) :=
      (hi2.mono hsub).inv fun z hz' => hi3 z (hsub hz')
    refine ⟨h4.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball _ hr0.ne']; exact h4.continuousOn
  have hbd : ∀ z ∈ frontier (ball z₀ r), ‖(F i z)⁻¹‖ ≤ (c / 2)⁻¹ := by
    intro z hz'
    rw [frontier_ball _ hr0.ne'] at hz'
    rw [norm_inv]
    refine inv_anti₀ (by positivity) ?_
    have h5 := hi1 z (sphere_subset_closedBall hz')
    have h6 : c ≤ ‖f z‖ := hmin hz'
    rw [dist_eq_norm] at h5
    have := norm_sub_norm_le (f z) (F i z)
    linarith
  have h7 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv hbd
    (subset_closure (mem_ball_self hr0))
  have h8 := hi1 z₀ (mem_closedBall_self hr0.le)
  rw [hf, dist_zero_left] at h8
  have h9 : 0 < ‖F i z₀‖ := norm_pos_iff.2 (hi3 z₀ h₀)
  rw [norm_inv, inv_le_inv₀ h9 (by positivity)] at h7
  linarith

end LeeYang
