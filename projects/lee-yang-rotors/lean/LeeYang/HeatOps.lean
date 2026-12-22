import LeeYang.Rotations

/-! The operator `lap` and its exponential on homogeneous polynomials, in coordinates. -/

open MvPolynomial Finset Filter Topology Module

namespace LeeYang

variable {m : ℕ}

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

/-! ### The operators as linear maps -/

noncomputable def eulerL (m : ℕ) : (PolyS m) →ₗ[ℂ] (PolyS m) :=
  ∑ j : Fin (m + 2), LinearMap.mulLeft ℂ (X (some j)) ∘ₗ (pderiv (some j)).toLinearMap

theorem eulerL_apply (P : PolyS m) : eulerL m P = euler P := by
  simp [eulerL, euler]

noncomputable def lapL (m : ℕ) : (PolyS m) →ₗ[ℂ] (PolyS m) :=
  LinearMap.mulLeft ℂ (X none ^ 2) ∘ₗ
      (∑ j : Fin (m + 2), (pderiv (some j)).toLinearMap ∘ₗ (pderiv (some j)).toLinearMap) -
    eulerL m ∘ₗ eulerL m - (m : ℂ) • eulerL m

theorem lapL_apply (P : PolyS m) : lapL m P = lap P := by
  simp [lapL, lap, eulerL_apply, mul_sum]

/-- The operator that corresponds to `-q·∂_q`. -/
noncomputable def dilL (m : ℕ) : (PolyS m) →ₗ[ℂ] (PolyS m) :=
  LinearMap.mulLeft ℂ (X (some 0) - X none) ∘ₗ
      ((pderiv none).toLinearMap - (pderiv (some 0)).toLinearMap) -
    ∑ i : Fin (m + 1), LinearMap.mulLeft ℂ (X (some i.succ)) ∘ₗ (pderiv (some i.succ)).toLinearMap

theorem dilL_apply (P : PolyS m) : dilL m P =
    (X (some 0) - X none) * (pderiv none P - pderiv (some 0) P) -
      ∑ i : Fin (m + 1), X (some i.succ) * pderiv (some i.succ) P := by
  simp [dilL]

theorem X_mul_pderiv_homog {P : PolyS m} {N : ℕ} (hP : P.IsHomogeneous N)
    (a b : Option (Fin (m + 2))) : (X a * pderiv b P).IsHomogeneous N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : P = C (coeff 0 P) := totalDegree_eq_zero_iff_eq_C.1
      ((totalDegree_zero_iff_isHomogeneous _).2 hP)
    rw [this, pderiv_C, mul_zero]; exact isHomogeneous_zero _ _ _
  · have := (isHomogeneous_X ℂ a).mul (hP.pderiv (i := b))
    rwa [show 1 + (N - 1) = N by omega] at this

theorem dilL_homog {P : PolyS m} {N : ℕ} (hP : P.IsHomogeneous N) :
    (dilL m P).IsHomogeneous N := by
  rw [dilL_apply, sub_mul, mul_sub, mul_sub]
  have h := X_mul_pderiv_homog hP
  exact (((h _ _).sub (h _ _)).sub ((h _ _).sub (h _ _))).sub
    (IsHomogeneous.sum _ _ _ fun i _ => h _ _)

theorem eval_dil (P : PolyS m) (q : Fin (m + 1) → ℂ) :
    eval q (pull (dilL m P)) = -D1 (pull P) q q := by
  have h : D1 (pull P) q q = ∑ i, q i * (2 * q i * eval (Xq q) (pderiv none P) +
      (-(2 * q i) * eval (Xq q) (pderiv (some 0) P) +
        2 * eval (Xq q) (pderiv (some i.succ) P))) := by
    refine sum_congr rfl fun i _ => ?_
    rw [eval_pderiv_pull, D1, Fintype.sum_option, Fin.sum_univ_succ, tang_none, tang_zero]
    simp only [tang_succ, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have h2 : D1 (pull P) q q = 2 * (∑ i, q i ^ 2) * (eval (Xq q) (pderiv none P) -
      eval (Xq q) (pderiv (some 0) P)) + ∑ i, 2 * q i * eval (Xq q) (pderiv (some i.succ) P) := by
    rw [h, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h2, eval_pull, dilL_apply]
  simp only [map_sub, map_mul, eval_X, map_sum, Xq_none, Xq_zero, Xq_succ]
  ring

/-! ### Coordinates on the space of homogeneous polynomials -/

instance finS (m N : ℕ) : FiniteDimensional ℂ (homogeneousSubmodule (Option (Fin (m + 2))) ℂ N) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ N)

noncomputable def dimS (m N : ℕ) : ℕ :=
  finrank ℂ (homogeneousSubmodule (Option (Fin (m + 2))) ℂ N)

noncomputable def coS (m N : ℕ) :
    Co (dimS m N) ≃ₗ[ℂ] homogeneousSubmodule (Option (Fin (m + 2))) ℂ N :=
  (finBasis ℂ (homogeneousSubmodule (Option (Fin (m + 2))) ℂ N)).equivFun.symm

noncomputable def emb (m N : ℕ) : Co (dimS m N) →ₗ[ℂ] (PolyS m) :=
  (homogeneousSubmodule (Option (Fin (m + 2))) ℂ N).subtype ∘ₗ (coS m N).toLinearMap

theorem emb_homog {N : ℕ} (w : Co (dimS m N)) : (emb m N w).IsHomogeneous N :=
  (mem_homogeneousSubmodule _ _).1 (coS m N w).2

theorem emb_surj {N : ℕ} {P : PolyS m} (hP : P.IsHomogeneous N) : ∃ w, emb m N w = P :=
  ⟨(coS m N).symm ⟨P, (mem_homogeneousSubmodule _ _).2 hP⟩, by simp [emb]⟩

/-- An operator on homogeneous polynomials in coordinates. -/
theorem exists_op {N : ℕ} (f : (PolyS m) →ₗ[ℂ] (PolyS m))
    (hf : ∀ P : PolyS m, P.IsHomogeneous N → (f P).IsHomogeneous N) :
    ∃ L : Co (dimS m N) →L[ℂ] Co (dimS m N), ∀ w, emb m N (L w) = f (emb m N w) := by
  refine ⟨LinearMap.toContinuousLinearMap ((coS m N).symm.toLinearMap ∘ₗ
    f.restrict (p := homogeneousSubmodule _ ℂ N) (q := homogeneousSubmodule _ ℂ N)
      (fun P hP => (mem_homogeneousSubmodule _ _).2 (hf P ((mem_homogeneousSubmodule _ _).1 hP)))
      ∘ₗ (coS m N).toLinearMap), fun w => ?_⟩
  simp [emb]

noncomputable def Phi (m N : ℕ) : Co (dimS m N) →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
  (aeval (XqP m)).toLinearMap ∘ₗ emb m N

theorem Phi_apply {N : ℕ} (w : Co (dimS m N)) : Phi m N w = pull (emb m N w) := rfl

theorem totalDegree_phi_le {n : ℕ} {ι : Type*} [Fintype ι] (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) :
    ∃ N, ∀ w, (Φ w).totalDegree ≤ N := by
  classical
  refine ⟨∑ b, (Φ (Pi.single b 1)).totalDegree, fun w => ?_⟩
  rw [phi_expand]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
  exact (totalDegree_smul_le _ _).trans
    (single_le_sum (f := fun b => (Φ (Pi.single b 1)).totalDegree) (fun _ _ => Nat.zero_le _)
      (mem_univ b))

/-- The series defining `heat` is the exponential of `lap` in coordinates. -/
theorem heat_hasSum {N : ℕ} (L : Co (dimS m N) →L[ℂ] Co (dimS m N))
    (hL : ∀ w, emb m N (L w) = lap (emb m N w)) (w : Co (dimS m N)) (t : ℝ)
    (x : Option (Fin (m + 2)) → ℂ) :
    HasSum (fun k : ℕ => ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * eval x (lap^[k] (emb m N w)))
      (eval x (emb m N (NormedSpace.exp (t • L) w))) := by
  let ev : (PolyS m) →ₗ[ℂ] ℂ := (aeval x).toLinearMap
  have hev : ∀ P, ev P = eval x P := fun P => by
    show aeval x P = _; rw [MvPolynomial.aeval_eq_eval]
  let l0 : (Co (dimS m N) →L[ℂ] Co (dimS m N)) →ₗ[ℂ] ℂ :=
    (ev ∘ₗ emb m N) ∘ₗ (ContinuousLinearMap.apply ℂ (Co (dimS m N)) w).toLinearMap
  have hl : ∀ T, l0 T = eval x (emb m N (T w)) := fun T => hev _
  have hpow : ∀ k : ℕ, emb m N ((L ^ k) w) = lap^[k] (emb m N w) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih, ← hL, pow_succ']; rfl
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • L)).mapL
    (LinearMap.toContinuousLinearMap l0)
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  rw [hl] at h
  refine h.congr_fun ?_
  intro k
  rw [hl, smul_pow]
  have e : (((k.factorial : ℂ)⁻¹ • (t ^ k • L ^ k)) w) =
      ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • ((L ^ k) w) := by
    show (k.factorial : ℂ)⁻¹ • ((t ^ k : ℝ) • ((L ^ k) w)) = _
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  rw [e, map_smul, smul_eval, hpow]

theorem heat_eq {N : ℕ} (L : Co (dimS m N) →L[ℂ] Co (dimS m N))
    (hL : ∀ w, emb m N (L w) = lap (emb m N w)) (w : Co (dimS m N)) (t : ℝ)
    (x : Option (Fin (m + 2)) → ℂ) :
    heat (emb m N w) t x = eval x (emb m N (NormedSpace.exp (t • L) w)) :=
  (heat_hasSum L hL w t x).tsum_eq

theorem pull_iter {P : PolyS m} {N : ℕ} (hP : P.IsHomogeneous N) (h : pull P = 0) (k : ℕ) :
    (lap^[k] P).IsHomogeneous N ∧ pull (lap^[k] P) = 0 := by
  induction k with
  | zero => exact ⟨hP, h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact ⟨lap_homog ih.1, pull_lap ih.1 ih.2⟩

/-- The flow does not kill a polynomial that is non-zero on the cone. -/
theorem flow_ne_zero {N : ℕ} (L : Co (dimS m N) →L[ℂ] Co (dimS m N))
    (hL : ∀ w, emb m N (L w) = lap (emb m N w)) (w : Co (dimS m N)) (t : ℝ)
    (h : Phi m N w ≠ 0) : Phi m N (NormedSpace.exp (t • L) w) ≠ 0 := by
  intro h0
  apply h
  set w' := NormedSpace.exp (t • L) w with hw'
  have hinv : NormedSpace.exp ((-t) • L) w' = w := by
    have h1 : NormedSpace.exp ((-t) • L) * NormedSpace.exp (t • L) = 1 := by
      rw [← exp_add_comm (((Commute.refl L).smul_left _).smul_right _), ← add_smul,
        neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    exact congrArg (fun T : Co (dimS m N) →L[ℂ] Co (dimS m N) => T w) h1
  apply MvPolynomial.funext
  intro q
  have h2 := heat_hasSum L hL w' (-t) (Xq q)
  have h3 : ∀ k : ℕ, (((-t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
      eval (Xq q) (lap^[k] (emb m N w')) = 0 := by
    intro k
    rw [← eval_pull, (pull_iter (emb_homog w') h0 k).2, map_zero, mul_zero]
  simp only [h3] at h2
  rw [hinv] at h2
  rw [Phi_apply, eval_pull, map_zero]
  exact h2.unique hasSum_zero

theorem exists_one (m N : ℕ) : ∃ w, Phi m N w = 1 := by
  have h : ((C (1 / 2 : ℂ) * (X none + X (some 0)) : PolyS m) ^ N).IsHomogeneous N := by
    have h1 : (C (1 / 2 : ℂ) * (X none + X (some 0)) : PolyS m).IsHomogeneous 1 := by
      have := (isHomogeneous_C (Option (Fin (m + 2))) (1 / 2 : ℂ)).mul
        ((isHomogeneous_X ℂ none).add (isHomogeneous_X ℂ (some (0 : Fin (m + 2)))))
      rwa [zero_add] at this
    simpa using h1.pow N
  obtain ⟨w, hw⟩ := emb_surj h
  refine ⟨w, ?_⟩
  apply MvPolynomial.funext
  intro q
  rw [Phi_apply, hw, eval_pull]
  simp only [map_pow, map_mul, map_add, eval_C, eval_X, Xq_none, Xq_zero, map_one]
  rw [show (1 / 2 : ℂ) * (1 + ∑ i, q i ^ 2 + (1 - ∑ i, q i ^ 2)) = 1 by ring, one_pow]

theorem exists_co (m : ℕ) {N : ℕ} (hN : 0 < N) (i : Fin (m + 1)) : ∃ w, Phi m N w = X i := by
  obtain ⟨u, hu⟩ := exists_one m (N - 1)
  have h : (C (1 / 2 : ℂ) * X (some i.succ) * emb m (N - 1) u : PolyS m).IsHomogeneous N := by
    have := ((isHomogeneous_C (Option (Fin (m + 2))) (1 / 2 : ℂ)).mul
      (isHomogeneous_X ℂ (some i.succ))).mul (emb_homog u)
    rwa [show 0 + 1 + (N - 1) = N by omega] at this
  obtain ⟨w, hw⟩ := emb_surj h
  refine ⟨w, ?_⟩
  apply MvPolynomial.funext
  intro q
  have hu' := congrArg (eval q) hu
  rw [Phi_apply, eval_pull, map_one] at hu'
  rw [Phi_apply, hw, eval_pull, map_mul, map_mul, hu', eval_C, eval_X, eval_X, Xq_succ]
  ring

end LeeYang
