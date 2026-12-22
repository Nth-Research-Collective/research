import LeeYang.NoFirstZero
import LeeYang.Generic

/-! Passage to the limit from the perturbed flow to the flow itself. -/

open MvPolynomial Finset Filter Topology

namespace LeeYang

variable {n m : ℕ}

theorem continuous_exp_op : Continuous (NormedSpace.exp : (Co n →L[ℂ] Co n) → _) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt

/-- Having no zeros on the closed ball is an open condition. -/
theorem open_nonzero (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) (w₀ : Co n)
    (h0 : ∀ q, CBall q → eval q (Φ w₀) ≠ 0) :
    ∀ᶠ w in 𝓝 w₀, ∀ q, CBall q → eval q (Φ w) ≠ 0 := by
  have hc := isCompact_cball (m := m)
  have h := hc.eventually_forall_of_forall_eventually (x₀ := w₀)
    (P := fun w q => eval q (Φ w) ≠ 0) (fun q hq => by
      have h1 := (continuous_eval_phi Φ).continuousAt (x := (w₀, q))
      exact h1.eventually_ne (h0 q hq))
  exact h

theorem heat_abstract (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) (N : ℕ)
    (hN : ∀ w, (Φ w).totalDegree ≤ N) (L B : Co n →L[ℂ] Co n)
    (hB : ∀ w q, eval q (Φ (B w)) = -D1 (Φ w) q q)
    (hstatic : ∀ w, (∀ q, Ball q → eval q (Φ w) ≠ 0) → ∀ q, CBall q → ¬ Ball q →
      eval q (Φ w) = 0 → (∃ i, eval q (pderiv i (Φ w)) ≠ 0) →
      ∃ (γ : ℝ → Fin (m + 1) → ℂ) (K : ℝ), (∀ᶠ τ in 𝓝[>] (0 : ℝ), CBall (γ τ) ∧
        ‖eval (γ τ) (Φ w) - τ * eval (γ τ) (Φ (L w))‖ ≤ K * τ ^ 2) ∧
        Tendsto γ (𝓝[>] 0) (𝓝 q))
    (one : Co n) (hone : Φ one = 1) (co : Fin (m + 1) → Co n) (hco : ∀ i, Φ (co i) = X i)
    (w₀ : Co n) (h0 : ∀ q, CBall q → eval q (Φ w₀) ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (hnz : Φ (NormedSpace.exp (t • L) w₀) ≠ 0)
    (q : Fin (m + 1) → ℂ) (hq : Ball q) :
    eval q (Φ (NormedSpace.exp (t • L) w₀)) ≠ 0 := by
  intro hbad
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => Nat.one_div_pos_of_nat
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hopen := open_nonzero Φ w₀ h0
  have hex : ∀ k : ℕ, ∃ w, dist w w₀ < ε k ∧ (∀ q, CBall q → eval q (Φ w₀) ≠ 0) ∧
      ((∀ q, CBall q → eval q (Φ w) ≠ 0) →
        ∀ q, CBall q → eval q (Φ (NormedSpace.exp (t • (L + ε k • B)) w)) ≠ 0) := by
    intro k
    obtain ⟨w, hw, hd⟩ := (generic_dense Φ (L + ε k • B) one hone co hco).exists_dist_lt w₀ (hε k)
    refine ⟨w, by rwa [dist_comm], h0, fun hw0 q hq => ?_⟩
    exact no_first_zero Φ N hN L B hB hstatic (ε k) (hε k) w hw0 hw t ht q hq
  choose w hwd _ hwz using hex
  have hwt : Tendsto w atTop (𝓝 w₀) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (hwd k).le) hεt)
  have hA : Tendsto (fun k => t • (L + ε k • B)) atTop (𝓝 (t • L)) := by
    have h1 := ((hεt.smul_const B).const_add L).const_smul t
    simpa using h1
  have hE : Tendsto (fun k => NormedSpace.exp (t • (L + ε k • B))) atTop
      (𝓝 (NormedSpace.exp (t • L))) := (continuous_exp_op.tendsto _).comp hA
  have hlim : Tendsto (fun k => NormedSpace.exp (t • (L + ε k • B)) (w k)) atTop
      (𝓝 (NormedSpace.exp (t • L) w₀)) := by
    have h := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Co n) (F := Co n)).continuous.tendsto
      (NormedSpace.exp (t • L), w₀)).comp (hE.prodMk_nhds hwt)
    exact h
  refine hnz (limit_ball Φ N hN _ _ hlim ?_ q hq hbad)
  filter_upwards [hwt.eventually hopen] with k hk y hy
  exact hwz k hk y hy.cball

end LeeYang
