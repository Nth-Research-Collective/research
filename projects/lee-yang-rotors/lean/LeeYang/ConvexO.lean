import Mathlib

/-! A real matrix of operator norm at most one is a convex combination of orthogonal matrices. -/

open Finset Module Matrix

namespace LeeYang

variable {n : ℕ}

theorem svd (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ x : Fin n → ℝ, ∑ i, (K *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2) :
    ∃ (U W : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ), Uᵀ * U = 1 ∧ W * Wᵀ = 1 ∧
      (∀ i, σ i ∈ Set.Icc (-1 : ℝ) 1) ∧ K = U * diagonal σ * Wᵀ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let T : E →ₗ[ℝ] E := Matrix.toEuclideanLin K
  have hT : ∀ (x : E) i, T x i = (K *ᵥ x.ofLp) i := fun x i => rfl
  have hnorm : ∀ x : E, ‖T x‖ ≤ ‖x‖ := by
    intro x
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact hK _
  let A : E →ₗ[ℝ] E := LinearMap.adjoint T ∘ₗ T
  have hA : A.IsSymmetric := by
    intro x y
    show inner ℝ (LinearMap.adjoint T (T x)) y = inner ℝ x (LinearMap.adjoint T (T y))
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hn : finrank ℝ E = n := by simp [E]
  let w := hA.eigenvectorBasis hn
  let l := hA.eigenvalues hn
  have hin : ∀ i j, inner ℝ (T (w i)) (T (w j)) = if i = j then l i else 0 := by
    intro i j
    have h1 : inner ℝ (T (w i)) (T (w j)) = inner ℝ (A (w i)) (w j) := by
      show _ = inner ℝ (LinearMap.adjoint T (T (w i))) (w j)
      rw [LinearMap.adjoint_inner_left]
    rw [h1, hA.apply_eigenvectorBasis, real_inner_smul_left, w.inner_eq_ite]
    split_ifs with h <;> simp [l]
  have hsq : ∀ i, l i = ‖T (w i)‖ ^ 2 := by
    intro i; rw [← real_inner_self_eq_norm_sq, hin, if_pos rfl]
  let σ : Fin n → ℝ := fun i => ‖T (w i)‖
  have hσ : ∀ i, σ i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    refine ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (norm_nonneg _), (hnorm _).trans ?_⟩
    rw [w.norm_eq_one]
  let u : Fin n → E := fun i => (σ i)⁻¹ • T (w i)
  let S : Set (Fin n) := {i | σ i ≠ 0}
  have hu : Orthonormal ℝ (S.restrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    show inner ℝ ((σ i)⁻¹ • T (w i)) ((σ j)⁻¹ • T (w j)) = _
    rw [real_inner_smul_left, real_inner_smul_right, hin]
    by_cases h : i = j
    · subst h
      have : σ i ≠ 0 := hi
      rw [if_pos rfl, if_pos rfl, hsq]
      show (σ i)⁻¹ * ((σ i)⁻¹ * σ i ^ 2) = 1
      field_simp
    · rw [if_neg h, if_neg (by simpa using h)]; ring
  obtain ⟨b, hb⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  have hTw : ∀ i, T (w i) = σ i • b i := by
    intro i
    by_cases h : σ i = 0
    · rw [h, zero_smul]; exact norm_eq_zero.1 h
    · rw [hb i h]; show _ = σ i • ((σ i)⁻¹ • T (w i)); rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  have horth : ∀ c : OrthonormalBasis (Fin n) ℝ E,
      (Matrix.of fun i j => c j i)ᵀ * (Matrix.of fun i j => c j i) = 1 := by
    intro c
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← c.inner_eq_ite i j, PiLp.inner_apply]
    exact sum_congr rfl fun k _ => by simp [mul_comm]
  refine ⟨Matrix.of fun i j => b j i, Matrix.of fun i j => w j i, σ, horth b,
    mul_eq_one_comm.1 (horth w), hσ, ?_⟩
  have h1 : K * (Matrix.of fun i j => w j i) = (Matrix.of fun i j => b j i) * diagonal σ := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h2 := congrArg (fun x : E => x i) (hTw j)
    have h3 : T (w j) i = σ j * b j i := h2
    show T (w j) i = b j i * σ j
    rw [h3, mul_comm]
  rw [← h1, Matrix.mul_assoc, mul_eq_one_comm.1 (horth w), Matrix.mul_one]

theorem convex_orth (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ x : Fin n → ℝ, ∑ i, (K *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2) :
    ∃ (ι : Type) (_ : Fintype ι) (θ : ι → ℝ) (R : ι → Matrix (Fin n) (Fin n) ℝ),
      (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧ (∀ i, (R i)ᵀ * R i = 1) ∧ K = ∑ i, θ i • R i := by
  classical
  obtain ⟨U, W, σ, hU, hW, hσ, hKe⟩ := svd K hK
  let f : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun s => U * diagonal s * Wᵀ
      map_add' := by
        intro x y; rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]; rfl
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] }
  have h1 : σ ∈ convexHull ℝ (Set.pi Set.univ fun _ : Fin n => ({-1, 1} : Set ℝ)) := by
    rw [convexHull_pi]
    intro i _
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]; exact hσ i
  have h2 : K ∈ convexHull ℝ (f '' Set.pi Set.univ fun _ : Fin n => ({-1, 1} : Set ℝ)) := by
    rw [← f.image_convexHull]; exact ⟨σ, h1, hKe.symm⟩
  rw [mem_convexHull_iff_exists_fintype] at h2
  obtain ⟨ι, hι, θ, z, h3, h4, h5, h6⟩ := h2
  refine ⟨ULift.{0} (Fin (Fintype.card ι)), inferInstance, fun i => θ ((Fintype.equivFin ι).symm i.down),
    fun i => z ((Fintype.equivFin ι).symm i.down), fun i => h3 _, ?_, ?_, ?_⟩
  · rw [← h4]
    exact (Equiv.ulift.trans (Fintype.equivFin ι).symm).sum_comp θ
  · intro i
    obtain ⟨s, hs, hz⟩ := h5 ((Fintype.equivFin ι).symm i.down)
    show (z _)ᵀ * z _ = 1
    rw [← hz]
    show (U * diagonal s * Wᵀ)ᵀ * (U * diagonal s * Wᵀ) = 1
    have h7 : diagonal s * diagonal s = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      rcases hs i (Set.mem_univ _) with h | h
      · rw [h]; norm_num
      · rw [Set.mem_singleton_iff.1 h]; norm_num
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      diagonal_transpose]
    calc W * (diagonal s * Uᵀ) * (U * diagonal s * Wᵀ)
        = W * (diagonal s * (Uᵀ * U) * diagonal s) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, h7, Matrix.mul_one, hW]
  · rw [← h6]
    exact ((Equiv.ulift.trans (Fintype.equivFin ι).symm).sum_comp fun i => θ i • z i).symm

end LeeYang
