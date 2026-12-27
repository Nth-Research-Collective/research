import C01.Extend
import C01.Transfer
import C01.Carry
set_option linter.all false

/-! # The carrier of the stages -/

open Filter Topology Set MeasureTheory
open scoped unitInterval NNReal

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### Mixtures of functionals in `ℓ₁(D)` -/

lemma integral_mem_ell {D : Set I} (hD : D.Countable) {T C : ℝ} (hT : 0 ≤ T) {w : ℝ → 𝕜} (hw : Continuous w)
    (R : ℝ → StrongDual 𝕜 C(I, 𝕜)) (hR : ∀ h, Continuous fun s => R s h) (hb : ∀ s h, ‖R s h‖ ≤ C * ‖h‖)
    (hm : ∀ s, 0 ≤ s → s ≤ T → R s ∈ ell 𝕜 D) : ∃ φ ∈ ell 𝕜 D, ∀ h, φ h = ∫ s in (0 : ℝ)..T, w s * R s h := by
  let M : C(I, 𝕜) →L[𝕜] C(Set.Icc (0 : ℝ) T, 𝕜) := LinearMap.mkContinuous
    { toFun := fun h => ⟨fun s => R s h, (hR h).comp continuous_subtype_val⟩
      map_add' := fun h g => by ext s; exact map_add (R s) h g
      map_smul' := fun c h => by ext s; exact map_smul (R s) c h } |C|
    fun h => (ContinuousMap.norm_le _ (by positivity)).2 fun s => (hb s h).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg h))
  have hc : ∀ g : C(Set.Icc (0 : ℝ) T, 𝕜), Continuous fun s : ℝ => w s * g (projIcc 0 T hT s) := fun g =>
    hw.mul (g.continuous.comp continuous_projIcc)
  have hi : ∀ g : C(Set.Icc (0 : ℝ) T, 𝕜), IntervalIntegrable (fun s : ℝ => w s * g (projIcc 0 T hT s)) volume 0 T :=
    fun g => (hc g).intervalIntegrable _ _
  let μ : StrongDual 𝕜 C(Set.Icc (0 : ℝ) T, 𝕜) := LinearMap.mkContinuous
    { toFun := fun g => ∫ s in (0 : ℝ)..T, w s * g (projIcc 0 T hT s)
      map_add' := fun g g' => by
        rw [← intervalIntegral.integral_add (hi g) (hi g')]
        exact intervalIntegral.integral_congr fun s _ => mul_add _ _ _
      map_smul' := fun c g => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => mul_left_comm _ _ _ } (∫ s in (0 : ℝ)..T, ‖w s‖)
    fun g => by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun s _ => ?_) ((hw.norm.mul continuous_const).intervalIntegrable _ _)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  refine ⟨μ.comp M, comp_mem_ell hD M (fun s => ?_) μ, fun h => ?_⟩
  · have : (delta 𝕜 s).comp M = R s := by ext h; rfl
    rw [this]; exact hm s s.2.1 s.2.2
  · change ∫ s in (0 : ℝ)..T, w s * R (projIcc 0 T hT s) h = _
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    beta_reduce
    rw [projIcc_of_mem hT hs]

/-! ### The carrier of a stage -/

lemma mem_ell_of_approx {K : Type*} [TopologicalSpace K] [CompactSpace K] {D : Set K} {φ : StrongDual 𝕜 C(K, 𝕜)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ ell 𝕜 D, ‖φ - ψ‖ ≤ ε) : φ ∈ ell 𝕜 D := by
  refine Metric.mem_of_closed' (isClosed_ell D) |>.2 fun ε hε => ?_
  obtain ⟨ψ, hψ, h1⟩ := h (ε / 2) (by positivity)
  exact ⟨ψ, hψ, by rw [dist_eq_norm]; exact h1.trans_lt (half_lt_self hε)⟩

lemma add_smul_sub_mem_ell {K : Type*} [TopologicalSpace K] [CompactSpace K] {D : Set K} {φ ψ χ : StrongDual 𝕜 C(K, 𝕜)}
    (h1 : φ ∈ ell 𝕜 D) (h2 : ψ ∈ ell 𝕜 D) (h3 : χ ∈ ell 𝕜 D) (c : 𝕜) : φ + c • (ψ - χ) ∈ ell 𝕜 D :=
  Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (Submodule.sub_mem _ h2 h3))

lemma step_carrier {K : Set I} {o : I} {S S' : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (H : Stage K o S) {l r y : I} (hg : IsGap K l r)
    (hy : (y : ℝ) = ((l : ℝ) + r) / 2) {lam : ℝ} (hl : 0 ≤ lam) (hS : IsStep S S' l r y o lam) {D : Set I} (hD : D.Countable)
    (hoD : o ∈ D) (hyD : y ∈ D) (hrow : ∀ t, 0 < t → ∀ x, (delta 𝕜 x).comp (S t) ∈ ell 𝕜 D) (t : ℝ≥0) (ht : 0 < t) (x : I) :
    (delta 𝕜 x).comp (S' t) ∈ ell 𝕜 D := by
  have ha : 0 < 1 + lam := by linarith
  have key : (delta 𝕜 y).comp (S' t) ∈ ell 𝕜 D := by
    refine mem_ell_of_approx fun ε hε => ?_
    let d : ℝ := min t (ε / (2 * (1 + lam)))
    have hd : 0 < d := lt_min ht (by positivity)
    have hdt : 0 ≤ (t : ℝ) - d := sub_nonneg.2 (min_le_left _ _)
    let R : ℝ → StrongDual 𝕜 C(I, 𝕜) := fun s => (lam : 𝕜) • (delta 𝕜 y).comp (S (s + d).toNNReal) + delta 𝕜 o
    have hRa : ∀ s h, R s h = (lam : 𝕜) * S (s + d).toNNReal h y + h o := fun _ _ => rfl
    obtain ⟨φ, hφ, hφ'⟩ := integral_mem_ell hD (C := lam + 1) hdt (w := fun s => (Real.exp ((1 + lam) * s) : 𝕜))
      (RCLike.continuous_ofReal.comp (by fun_prop)) R
      (fun h => by
        simp only [hRa]
        exact (continuous_const.mul ((continuous_orbit H.cont h y).comp (continuous_id.add continuous_const))).add continuous_const)
      (fun s h => by
        rw [hRa]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hl]
        have := mul_le_mul_of_nonneg_left (H.orbit_le hl h (s + d).toNNReal y) hl
        linarith [h.norm_coe_le_norm o])
      (fun s hs _ => Submodule.add_mem _ (Submodule.smul_mem _ _ (hrow _ (Real.toNNReal_pos.2 (by linarith)) y)) (delta_mem hoD))
    refine ⟨(Real.exp (-((1 + lam) * (t - d))) : 𝕜) • (delta 𝕜 y + φ),
      Submodule.smul_mem _ _ (Submodule.add_mem _ (delta_mem hyD) hφ), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun h => ?_
    have h1 : ((delta 𝕜 y).comp (S' t) - (Real.exp (-((1 + lam) * (t - d))) : 𝕜) • (delta 𝕜 y + φ)) h =
        (Real.exp (-((1 + lam) * (t - d))) : 𝕜) * (vv S y o lam d h - h y) := by
      have h2 : S' t h y = vv S y o lam ((t - d) + d) h := by rw [step_y hg hy hS, sub_add_cancel]
      change S' t h y - (Real.exp (-((1 + lam) * (t - d))) : 𝕜) * (h y + φ h) = _
      rw [h2, vv_shift H.cont y o hdt hd.le, hφ']
      simp only [hRa]; ring
    have h3 := vv_bound H.cont y o hl hd.le h (h y) (b := 0) (W := fun _ => 2 * (1 + lam) * ‖h‖)
      (Φ := fun s => 2 * ‖h‖ * Real.exp ((1 + lam) * s)) continuous_const (fun s => by
        have h3 := (((hasDerivAt_id s).const_mul (1 + lam)).exp).const_mul (2 * ‖h‖)
        exact h3.congr_deriv (by simp only [id]; ring)) (by simp) (fun s _ _ => by
        have h4 : (lam : 𝕜) * S s.toNNReal h y + h o - ((1 + lam : ℝ) : 𝕜) * h y =
            (lam : 𝕜) * (S s.toNNReal h y - h y) + (h o - h y) := by push_cast; ring
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hl]
        have h5 : ‖S s.toNNReal h y - h y‖ ≤ 2 * ‖h‖ := (norm_sub_le _ _).trans (by
          linarith [h.norm_coe_le_norm y, H.orbit_le hl h s.toNNReal y])
        have h6 : ‖h o - h y‖ ≤ 2 * ‖h‖ := (norm_sub_le _ _).trans (by linarith [h.norm_coe_le_norm o, h.norm_coe_le_norm y])
        have h7 := mul_le_mul_of_nonneg_left h5 hl
        linarith)
    have h4 : Real.exp (-((1 + lam) * d)) * (0 + (2 * ‖h‖ * Real.exp ((1 + lam) * d) - 2 * ‖h‖ * Real.exp ((1 + lam) * 0))) =
        2 * ‖h‖ * (1 - Real.exp (-((1 + lam) * d))) := by
      have h5 : Real.exp (-((1 + lam) * d)) * Real.exp ((1 + lam) * d) = 1 := by rw [← Real.exp_add]; simp
      rw [mul_zero, Real.exp_zero]; linear_combination (2 * ‖h‖) * h5
    have h5 : 1 - Real.exp (-((1 + lam) * d)) ≤ (1 + lam) * d := by linarith [Real.add_one_le_exp (-((1 + lam) * d))]
    have h6 : (1 + lam) * d ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (t : ℝ) (ε / (2 * (1 + lam)))) ha.le
      refine this.trans (le_of_eq ?_); field_simp
    rw [h1, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))).trans (h3.trans ?_)
    rw [h4]
    nlinarith [norm_nonneg h]
  have h1 : (delta 𝕜 x).comp (S' t) = (delta 𝕜 x).comp (S t) +
      (tentR l r y x : 𝕜) • ((delta 𝕜 y).comp (S' t) - (delta 𝕜 y).comp (S t)) := by
    ext h
    change S' t h x = S t h x + (tentR l r y x : 𝕜) * (S' t h y - S t h y)
    rw [step_y hg hy hS, step_apply hS, mul_comm]
  rw [h1]
  exact add_smul_sub_mem_ell (hrow t ht x) key (hrow t ht y) _

lemma base_carrier {ι : Omega → I} {y l r : ℕ → I} (hB : IsBisection ι y l r) {D : Set I} (hD : ∀ u ∈ (Df : Set Omega), ι u ∈ D)
    (t : ℝ≥0) (ht : 0 < t) (x : I) : (delta 𝕜 x).comp (baseOp hB.emb (treeOp 𝕜) t) ∈ ell 𝕜 D := by
  have h1 : ∀ u, ((delta 𝕜 u).comp (treeOp 𝕜 t)).comp (compOp 𝕜 ⟨hB.emb, hB.emb.cont⟩) ∈ ell 𝕜 D := fun u =>
    comp_mem_ell_of_rows (D := (Df : Set Omega)) (compOp 𝕜 ⟨hB.emb, hB.emb.cont⟩)
      (fun v hv => delta_mem (𝕜 := 𝕜) (hD v hv)) (row_mem_ell ht u)
  have h2 : (delta 𝕜 x).comp (baseOp hB.emb (treeOp 𝕜) t) =
      ((1 - hB.emb.θ x : ℝ) : 𝕜) • ((delta 𝕜 (hB.emb.l x)).comp (treeOp 𝕜 t)).comp (compOp 𝕜 ⟨hB.emb, hB.emb.cont⟩) +
      ((hB.emb.θ x : ℝ) : 𝕜) • ((delta 𝕜 (hB.emb.r x)).comp (treeOp 𝕜 t)).comp (compOp 𝕜 ⟨hB.emb, hB.emb.cont⟩) := by
    ext h; rfl
  rw [h2]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h1 _)) (Submodule.smul_mem _ _ (h1 _))

end C01
