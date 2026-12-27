import C01.Homs
import C01.Main1
set_option linter.all false

/-! # Corollary 10 -/

open Set Finset Topology
open scoped unitInterval

noncomputable section

namespace C01

universe u

/-- No Banach lattice that is complemented in `C[0,1]` and has a separable dual contains a copy of `E`. -/
theorem no_lattice {X : Type u} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
    [NormedSpace ℝ X] [IsOrderedModule ℝ X] (S : C(I, ℝ) →L[ℝ] X) (T : X →L[ℝ] C(I, ℝ)) (hST : ∀ x, S (T x) = x)
    (hsep : HasSeparableDual ℝ X) (U : E ℝ →L[ℝ] X) {c : ℝ} (hc : 0 < c) (hU : ∀ x, c * ‖x‖ ≤ ‖U x‖) : False := by
  have hC := upC_pos S T
  let Ex : Set (WeakDual ℝ X) := {φ ∈ (dualK X).extremePoints ℝ | φ ≠ 0}
  haveI : TopologicalSpace.SeparableSpace (StrongDual ℝ X) := hsep
  have hcount : Countable Ex := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun φ : Ex => Metric.ball (WeakDual.toStrongDual φ.1) (1 / 4))
      (fun φ ψ h => ?_) (fun φ => Metric.isOpen_ball) fun φ => ⟨WeakDual.toStrongDual φ.1, Metric.mem_ball_self (by norm_num)⟩
    exact Metric.ball_disjoint_ball (by
      have := dist_extreme φ.2.1 ψ.2.1 φ.2.2 ψ.2.2 fun e => h (Subtype.ext e); linarith)
  let p : Seminorm ℝ (E ℝ) := (pK (X := X)).comp U.toLinearMap
  have hp1 : ∀ x, (upC S T)⁻¹ * c * ‖x‖ ≤ p x := fun x => by
    refine le_trans ?_ (norm_le_pK hC (fun l hl => norm_sup0_le S T hST l hl) (U x))
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hU x) (by positivity)
  have hp2 : ∀ x, p x ≤ ‖U‖ * ‖x‖ := fun x => (pK_le (U x)).trans (U.le_opNorm x)
  have hdom : ∀ φ ∈ dualK X, ∀ x : E ℝ, ‖φ (U x)‖ ≤ p x := fun φ h x =>
    (pos_abs_le (φ := wlin φ) h.1 (U x)).trans (le_pK h (U x))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → WeakDual ℝ X, (∀ n, f n ∈ dualK X) ∧ ∀ φ ∈ Ex, ∃ n, f n = φ := by
    rcases isEmpty_or_nonempty Ex with h | h
    · exact ⟨fun _ => 0, fun _ => zero_mem_dualK, fun φ hφ => (h.false ⟨φ, hφ⟩).elim⟩
    · obtain ⟨g, hg⟩ := exists_surjective_nat Ex
      exact ⟨fun n => (g n).1, fun n => (g n).2.1.1, fun φ hφ => (hg ⟨φ, hφ⟩).imp fun n hn => congrArg Subtype.val hn⟩
  obtain ⟨x, hx1, hx⟩ := exists_not_attained p (mul_pos (inv_pos.2 hC) hc) hp1 hp2
    (fun n => (WeakDual.toStrongDual (f n)).comp U) fun n x => hdom _ (hf.1 n) x
  obtain ⟨φ, h1, h2⟩ := pK_attained (U x)
  have hpx : p x = φ |U x| := h2
  have h0 : φ ≠ 0 := by
    rintro rfl
    rw [hx1] at hpx; exact one_ne_zero hpx
  obtain ⟨n, hn⟩ := hf.2 φ ⟨h1, h0⟩
  refine absurd (hx n) (not_lt.2 ?_)
  change p x ≤ ‖f n (U x)‖
  have hpos : Pos (wlin φ) := h1.1.1
  rw [hn, hpx, ← posPart_add_negPart, map_add]
  have e1 : φ (U x)⁺ = max (φ (U x)) 0 := (homAt_of_extreme h1 (U x)).posPart hpos
  have e2 : φ (U x)⁻ = max (-φ (U x)) 0 := (homAt_of_extreme h1 (U x)).negPart hpos
  rw [e1, e2, Real.norm_eq_abs]
  rcases le_total 0 (φ (U x)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

/-- Corollary 10. -/
theorem corollary10 : Corollary10.{u} := by
  refine ⟨exists_constructed ℝ, fun P h => ?_⟩
  obtain ⟨hP, Φ, c, hc, hΦ⟩ := main_of_constructed.{u} ℝ h
  refine ⟨hP, ?_⟩
  intro X _ _ _ _ _ _ _
  refine ⟨fun e => ?_⟩
  obtain ⟨c', hc', he⟩ := exists_lower_bound (𝕜 := ℝ) (V := P.toLinearMap.range) (W := X) e
  let π : C(I, ℝ) →L[ℝ] P.toLinearMap.range := P.codRestrict _ fun f => ⟨f, rfl⟩
  have hπ : ∀ z : P.toLinearMap.range, π z = z := by
    rintro ⟨_, f, rfl⟩
    exact Subtype.ext (congrArg (fun T => T f) hP.idem)
  refine no_lattice ((e : _ →L[ℝ] X).comp π) (P.toLinearMap.range.subtypeL.comp (e.symm : X →L[ℝ] _)) (fun x => ?_)
    (HasSeparableDual.of_equiv (𝕜 := ℝ) (V := P.toLinearMap.range) (W := X) e hP.separable_dual) ((e : _ →L[ℝ] X).comp Φ) (mul_pos hc' hc) fun x => ?_
  · change e (π (e.symm x : P.toLinearMap.range)) = x
    rw [hπ, ContinuousLinearEquiv.apply_symm_apply]
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hΦ x) hc'.le).trans (he (Φ x))

end C01
