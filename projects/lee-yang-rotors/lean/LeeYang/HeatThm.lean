import LeeYang.HeatLimit
import LeeYang.HeatOps

/-! The heat-flow theorem: the heat flow of the sphere preserves zero-freeness on the Lie ball. -/

open MvPolynomial Finset Filter Topology Module

namespace LeeYang

variable {m : ℕ}

/-- **Heat-flow theorem.**  If a homogeneous polynomial `P(X₀, X)` has no zero on the closed Lie
ball, then for every `t ≥ 0` its heat flow `e^{tΔ} P` has no zero in the open Lie ball. -/
theorem heat_flow {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (hz : ∀ q : Fin (m + 1) → ℂ, lieNorm q ≤ 1 → eval (Xq q) P ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (q : Fin (m + 1) → ℂ) (hq : lieNorm q < 1) : heat P t (Xq q) ≠ 0 := by
  obtain ⟨w, rfl⟩ := emb_surj hP
  obtain ⟨L, hL⟩ := exists_op (m := m) (N := N) (lapL m) (fun P hP => by
    rw [lapL_apply]; exact lap_homog hP)
  simp only [lapL_apply] at hL
  rw [heat_eq L hL]
  have h0 : ∀ q, CBall q → eval q (Phi m N w) ≠ 0 := fun q hq => by
    rw [Phi_apply, eval_pull]; exact hz q ((lieNorm_le_one_iff q).2 hq)
  have hne : Phi m N w ≠ 0 := by
    intro h; exact h0 q ((lieNorm_lt_one_iff q).1 hq).cball (by rw [h, map_zero])
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- constants
    set w' := NormedSpace.exp (t • L) w
    have h1 := flow_ne_zero L hL w t hne
    have h2 : emb m 0 w' = C (coeff 0 (emb m 0 w')) := totalDegree_eq_zero_iff_eq_C.1
      ((totalDegree_zero_iff_isHomogeneous _).2 (emb_homog w'))
    intro h3
    apply h1
    rw [Phi_apply]
    rw [h2, eval_C] at h3
    rw [h2, h3, map_zero, pull, map_zero]
  · obtain ⟨B, hB⟩ := exists_op (m := m) (N := N) (dilL m) (fun P hP => dilL_homog hP)
    obtain ⟨K, hK⟩ := totalDegree_phi_le (Phi m N)
    obtain ⟨one, hone⟩ := exists_one m N
    choose co hco using exists_co m hN
    have := heat_abstract (Phi m N) K hK L B
      (fun w q => by rw [Phi_apply, hB, eval_dil]; rfl)
      (fun w hw q hq hnb h0 h1 => by
        have := static (emb_homog w) hw q hq hnb h0 h1
        rw [← hL] at this
        exact this)
      one hone co hco w h0 t ht (flow_ne_zero L hL w t hne) q ((lieNorm_lt_one_iff q).1 hq)
    rwa [Phi_apply, eval_pull] at this

end LeeYang
