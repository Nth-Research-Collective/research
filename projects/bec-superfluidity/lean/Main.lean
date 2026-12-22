import Cooling

/-! The frozen hard-core statements. -/

noncomputable section

open scoped Topology
open Challenge Filter

namespace Bec

open TorusGeom TorusFlow Cooling

/-- Theorem 1 of the paper, at positive temperature and after cooling. -/
theorem hardCoreFinite : Challenge.hardCoreFinite := by
  intro d L t μ ht q α hq hpos
  have hwarm : ∀ β : ℝ, 0 < β → 1 / ((L : ℝ) + 3) < condensate d L t μ β →
      stiffness t μ β (profile q α) ≥ bound L (condensate d L t μ β) := fun β hβ hn =>
    positive_temperature ht hβ _ (profile_periodic q α hq) hpos hn
  refine ⟨hwarm, ?_⟩
  have h₁ (x y : Torus d L) := corr_tendsto (fun _ : Torus d L => -μ) (weight_nonneg ht)
    (weight_symm t) x y
  choose l hl using h₁
  obtain ⟨s, hs⟩ := curvature_tendsto (fun _ : Torus d L => -μ) (weight_nonneg ht) (weight_symm t)
    (weight_diag t) (connected ht) (phase_antisymm (profile q α))
  obtain ⟨n, hn⟩ : ∃ n, Tendsto (condensate d L t μ) atTop (𝓝 n) :=
    ⟨_, (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => hl x y).div_const _⟩
  have hs' : Tendsto (fun β => stiffness t μ β (profile q α)) atTop
      (𝓝 (s / (2 * t * normSq (profile q α)))) := hs.div_const _
  refine ⟨n, _, hn, hs', fun hlt => ?_⟩
  have hb : Tendsto (fun β => bound L (condensate d L t μ β)) atTop (𝓝 (bound L n)) := by
    unfold bound
    refine Tendsto.const_mul _ ((Real.continuous_exp.tendsto _).comp ?_)
    exact tendsto_const_nhds.div (hn.sub_const _) (sub_pos.mpr hlt).ne'
  refine le_of_tendsto_of_tendsto hb hs' ?_
  filter_upwards [hn.eventually (lt_mem_nhds hlt), eventually_gt_atTop 0] with β h₂ h₃
  exact hwarm β h₃ h₂

/-- The frozen target. -/
theorem frozen : Challenge.frozen := ⟨hardCoreFinite, Flow.folding⟩

end Bec

#print axioms Bec.hardCoreFinite
#print axioms Bec.Flow.folding
#print axioms Bec.frozen
