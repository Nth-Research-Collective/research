import Reflect

/-! The one-copy fold across a reflection plane. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Reflect

open LocalFold ProductFold OccupationFold SiteAlgebra Cone Gibbs PhysicalPhase Pairing Corr FoldMap

variable {X : Type} [Fintype X] [DecidableEq X] {w : X → X → ℝ} {v : X → ℝ} (R : Mirror w v)

/-- The folded basis on a rung of the half, the occupation basis on a fixed site. -/
def u (x : X) : Rung := if R.θ x = x then 1 else basis

theorem u_left (x : X) : (u R x)ᴴ * u R x = 1 := by
  unfold u
  split_ifs
  · simp
  · exact basis_left

theorem u_right (x : X) : u R x * (u R x)ᴴ = 1 := by
  unfold u
  split_ifs
  · simp
  · exact basis_right

def U : ProductFold.Op X := tensorAll (u R)

theorem U_left : (U R)ᴴ * U R = 1 := by
  simp [U, tensorAll_star, tensorAll_mul, u_left]

theorem U_right : U R * (U R)ᴴ = 1 := by
  simp [U, tensorAll_star, tensorAll_mul, u_right]

/-- Conjugation by the site-dependent basis. -/
def conjU : ProductFold.Op X →ₐ[ℂ] ProductFold.Op X :=
  AlgHom.ofLinearMap
    { toFun := fun T => (U R)ᴴ * T * U R
      map_add' := fun S T => by rw [mul_add, add_mul]
      map_smul' := fun c T => by simp }
    (by change (U R)ᴴ * 1 * U R = 1; rw [mul_one, U_left])
    (fun S T => by
      change (U R)ᴴ * (S * T) * U R = (U R)ᴴ * S * U R * ((U R)ᴴ * T * U R)
      calc _ = (U R)ᴴ * S * 1 * T * U R := by simp only [mul_assoc, one_mul]
        _ = _ := by rw [← U_right R]; simp only [mul_assoc])

theorem conjU_apply (T : ProductFold.Op X) : conjU R T = (U R)ᴴ * T * U R := rfl

theorem conjU_atSite (x : X) (B : Rung) :
    conjU R (atSite x B) = atSite x ((u R x)ᴴ * B * u R x) := by
  rw [conjU_apply]
  unfold U atSite
  rw [tensorAll_star, tensorAll_mul, tensorAll_mul]
  congr 1
  funext z
  by_cases h : z = x
  · subst z
    simp
  · simp [Function.update_of_ne h, u_left]

def leftAlg : Challenge.Op X →ₐ[ℂ] DoubleOp X :=
  AlgHom.ofLinearMap
    { toFun := fun T => tensor T 1
      map_add' := fun S T => Matrix.add_kronecker S T _
      map_smul' := fun c T => Matrix.smul_kronecker c T _ }
    Matrix.one_kronecker_one (fun S T => by
      change tensor (S * T) 1 = tensor S 1 * tensor T 1
      rw [tensor_mul, one_mul])

/-- The complete change of variables for one copy. -/
def phi : Challenge.Op X →ₐ[ℂ] ProductFold.Op X :=
  (conjU R).comp ((toRung : DoubleOp X ≃ₐ[ℂ] ProductFold.Op X).toAlgHom.comp
    ((swapAlg R).comp leftAlg))

theorem phi_apply (T : Challenge.Op X) : phi R T = conjU R (toRung (swapAlg R (tensor T 1))) := rfl

theorem phi_star (T : Challenge.Op X) : phi R Tᴴ = (phi R T)ᴴ := by
  rw [phi_apply, phi_apply, conjU_apply, conjU_apply]
  have h : tensor Tᴴ (1 : Challenge.Op X) = (tensor T 1)ᴴ := by
    rw [Flow.tensor_star, Matrix.conjTranspose_one]
  have h' : swapAlg R (tensor T 1)ᴴ = (swapAlg R (tensor T 1))ᴴ := rfl
  rw [h, h', toRung_star]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem trace_phi (T : Challenge.Op X) :
    trace (phi R T) = trace T * (Fintype.card (Config X) : ℂ) := by
  rw [phi_apply, conjU_apply, Matrix.trace_mul_comm, ← mul_assoc, U_right, one_mul]
  have h₁ (S : DoubleOp X) : trace (toRung S) = trace S :=
    (occupationIndex X).symm.sum_comp fun p => S p p
  have h₂ (S : DoubleOp X) : trace (swapAlg R S) = trace S :=
    (swapEquiv R).symm.sum_comp fun p => S p p
  rw [h₁, h₂, trace_tensor, trace_one]

/-! ### Images of the site operators -/

def Cs (x : X) : ProductFold.Op X := atSite x cLadder
def Ss (x : X) : ProductFold.Op X := atSite x sLadder
def Bs (x : X) : ProductFold.Op X := atSite x b₁

theorem b₁_split : b₁ = q • (cOcc + Complex.I • sOcc) := by
  have h : q • (cOcc + Complex.I • sOcc) = (q ^ 2 * (1 - Complex.I ^ 2)) • b₁ +
      (q ^ 2 * (1 + Complex.I ^ 2)) • b₂ := by
    unfold cOcc sOcc
    module
  rw [h, q_sq, Complex.I_sq]
  norm_num

theorem b₂_split : b₂ = q • (cOcc - Complex.I • sOcc) := by
  have h : q • (cOcc - Complex.I • sOcc) = (q ^ 2 * (1 + Complex.I ^ 2)) • b₁ +
      (q ^ 2 * (1 - Complex.I ^ 2)) • b₂ := by
    unfold cOcc sOcc
    module
  rw [h, q_sq, Complex.I_sq]
  norm_num

theorem fold_b₁ : basisᴴ * b₁ * basis = q • (cLadder + Complex.I • sLadder) := by
  rw [← fold_c, ← fold_s]
  conv_lhs => rw [b₁_split]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]

theorem fold_b₂ : basisᴴ * b₂ * basis = q • (cLadder - Complex.I • sLadder) := by
  rw [← fold_c, ← fold_s]
  conv_lhs => rw [b₂_split]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

theorem ne_of_mem {x : X} (h : R.A x) : R.θ x ≠ x := fun he => R.disjoint x h (by rwa [he])

theorem phi_half {x : X} (h : R.A x) :
    phi R (annihilate x) = q • (Cs x + Complex.I • Ss x) := by
  rw [phi_apply, swap_left R x (R.disjoint x h), reindex_b₁, conjU_atSite, u,
    if_neg (ne_of_mem R h), fold_b₁, atSite_smul, atSite_add, atSite_smul]
  rfl

theorem phi_mirror {x : X} (h : R.A x) :
    phi R (annihilate (R.θ x)) = q • (Cs x - Complex.I • Ss x) := by
  have h' : R.A (R.θ (R.θ x)) := by rwa [R.invol]
  rw [phi_apply, swap_right R _ h', R.invol, reindex_b₂, conjU_atSite, u,
    if_neg (ne_of_mem R h), fold_b₂, sub_eq_add_neg, ← neg_smul, atSite_smul, atSite_add,
    atSite_smul, neg_smul, ← sub_eq_add_neg]
  rfl

theorem phi_fixed {x : X} (h : R.θ x = x) : phi R (annihilate x) = Bs x := by
  have h' : ¬R.A (R.θ x) := fun hA => R.disjoint x (h ▸ hA) hA
  rw [phi_apply, swap_left R x h', reindex_b₁, conjU_atSite, u, if_pos h]
  simp [Bs]

theorem phi_hop (x y : X) :
    phi R (hop x y) = (phi R (annihilate x))ᴴ * phi R (annihilate y) := by
  rw [hop, map_mul, phi_star]

section Algebra

variable {n : Type*} [Fintype n] (C S C' S' : Matrix n n ℂ)

theorem star_plus : (q • (C + Complex.I • S))ᴴ = q • (Cᴴ - Complex.I • Sᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_q,
    show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← sub_eq_add_neg]

theorem star_minus : (q • (C - Complex.I • S))ᴴ = q • (Cᴴ + Complex.I • Sᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_q,
    show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_neg_eq_add]

theorem channel_sum : (q • (C + Complex.I • S))ᴴ * (q • (C' + Complex.I • S')) +
    (q • (C - Complex.I • S))ᴴ * (q • (C' - Complex.I • S')) = Cᴴ * C' + Sᴴ * S' := by
  rw [star_plus, star_minus]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul, mul_sub]
  have h : ∀ P Q K L : Matrix n n ℂ,
      q • (q • (P + Complex.I • K - (Complex.I • L + Complex.I • Complex.I • Q))) +
        q • (q • (P - Complex.I • K + (Complex.I • L - Complex.I • Complex.I • Q))) =
      (q ^ 2 * 2) • P + (q ^ 2 * (-2) * Complex.I ^ 2) • Q := by
    intro P Q K L
    module
  have hq : q ^ 2 * 2 = 1 := by rw [q_sq]; norm_num
  have hq' : q ^ 2 * (-2) * Complex.I ^ 2 = 1 := by rw [q_sq, Complex.I_sq]; norm_num
  have e := h (Cᴴ * C') (Sᴴ * S') (Cᴴ * S') (Sᴴ * C')
  rw [hq, hq', one_smul, one_smul] at e
  rw [← e]
  module

theorem channel_cross : (q • (C + Complex.I • S))ᴴ * (q • (C' - Complex.I • S')) +
    (q • (C - Complex.I • S))ᴴ * (q • (C' + Complex.I • S')) = Cᴴ * C' - Sᴴ * S' := by
  have h := channel_sum C S C' (-S')
  simp only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_neg] at h
  exact h

theorem channel_diff : (q • (C + Complex.I • S) - q • (C - Complex.I • S))ᴴ *
    (q • (C' + Complex.I • S') - q • (C' - Complex.I • S')) = (2 : ℂ) • (Sᴴ * S') := by
  have h (P Q : Matrix n n ℂ) : q • (P + Complex.I • Q) - q • (P - Complex.I • Q) =
      (2 * q * Complex.I) • Q := by module
  rw [h, h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have hs : star (2 * q * Complex.I) = -(2 * q * Complex.I) := by
    simp
  rw [hs]
  linear_combination (-4 * Complex.I ^ 2) * q_sq - 2 * Complex.I_sq

end Algebra

end Bec.Reflect

#print axioms Bec.Reflect.phi_half
#print axioms Bec.Reflect.phi_mirror
#print axioms Bec.Reflect.channel_diff
#print axioms Bec.Reflect.trace_phi
