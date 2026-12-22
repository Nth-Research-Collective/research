import LocalFold

/-! Tensor products over all sites, with the identity on spectator sites. -/

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Bec.ProductFold

open LocalFold

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Spin (X : Type) := X → Fin 4
abbrev Op (X : Type) := Matrix (Spin X) (Spin X) ℂ

def tensorAll (A : X → Rung) : Op X := fun p q => ∏ x, A x (p x) (q x)

theorem tensorAll_mul (A B : X → Rung) :
    tensorAll A * tensorAll B = tensorAll (fun x => A x * B x) := by
  ext p q
  simp only [Matrix.mul_apply, tensorAll, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun x s => A x (p x) s * B x s (q x))).symm

omit [DecidableEq X] in
theorem tensorAll_star (A : X → Rung) : (tensorAll A)ᴴ = tensorAll (fun x => (A x)ᴴ) := by
  ext p q
  simp [tensorAll, Matrix.conjTranspose_apply]

omit [DecidableEq X] in
@[simp] theorem tensorAll_one : tensorAll (fun _ : X => (1 : Rung)) = 1 := by
  ext p q
  simp [tensorAll, Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

def productBasis : Op X := tensorAll fun _ => basis

theorem productBasis_left : (productBasis : Op X)ᴴ * productBasis = 1 := by
  simp [productBasis, tensorAll_star, tensorAll_mul, basis_left]

theorem productBasis_right : (productBasis : Op X) * productBasisᴴ = 1 := by
  simp [productBasis, tensorAll_star, tensorAll_mul, basis_right]

def fold (P : Op X) : Op X := productBasisᴴ * P * productBasis

theorem fold_tensorAll (A : X → Rung) :
    fold (tensorAll A) = tensorAll (fun x => basisᴴ * A x * basis) := by
  simp [fold, productBasis, tensorAll_star, tensorAll_mul]

theorem fold_add (P Q : Op X) : fold (P + Q) = fold P + fold Q := by
  simp [fold, mul_add, add_mul]

theorem fold_mul (P Q : Op X) : fold (P * Q) = fold P * fold Q := by
  simp only [fold, mul_assoc]
  rw [← mul_assoc (productBasis : Op X), productBasis_right, one_mul]

theorem fold_star (P : Op X) : fold Pᴴ = (fold P)ᴴ := by
  simp [fold, Matrix.conjTranspose_mul, mul_assoc]

def atSite (x : X) (A : Rung) : Op X := tensorAll (Function.update (fun _ => 1) x A)

theorem fold_atSite (x : X) (A : Rung) :
    fold (atSite x A) = atSite x (basisᴴ * A * basis) := by
  unfold atSite
  rw [fold_tensorAll]
  congr 1
  funext z
  by_cases h : z = x
  · subst z
    simp
  · simp [Function.update_of_ne h, basis_left]

theorem atSite_apply (x : X) (A : Rung) (p q : Spin X) :
    atSite x A p q = A (p x) (q x) * ∏ z ∈ Finset.univ.erase x,
      (1 : Rung) (p z) (q z) := by
  rw [atSite, tensorAll, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]

theorem atSite_add (x : X) (A B : Rung) : atSite x (A + B) = atSite x A + atSite x B := by
  ext p q
  simp [atSite_apply, Matrix.add_apply, add_mul]

theorem atSite_smul (x : X) (r : ℂ) (A : Rung) :
    atSite x (r • A) = r • atSite x A := by
  ext p q
  simp [atSite_apply, Matrix.smul_apply, mul_assoc]

theorem atSite_star (x : X) (A : Rung) : (atSite x A)ᴴ = atSite x Aᴴ := by
  unfold atSite
  rw [tensorAll_star]
  congr 1
  funext z
  by_cases h : z = x
  · subst z
    simp
  · simp [Function.update_of_ne h]

theorem atSite_mul (x : X) (A B : Rung) : atSite x A * atSite x B = atSite x (A * B) := by
  unfold atSite
  rw [tensorAll_mul]
  congr 1
  funext z
  by_cases h : z = x
  · subst z
    simp
  · simp [Function.update_of_ne h]

theorem product_fold_c (x : X) : fold (atSite x cOcc) = atSite x cLadder := by
  rw [fold_atSite, fold_c]

theorem product_fold_s (x : X) : fold (atSite x sOcc) = atSite x sLadder := by
  rw [fold_atSite, fold_s]

theorem product_fold_number (x : X) :
    fold ((atSite x b₁)ᴴ * atSite x b₁ + (atSite x b₂)ᴴ * atSite x b₂) =
      atSite x (Matrix.diagonal ![0, 1, 1, 2]) := by
  rw [atSite_star, atSite_star, atSite_mul, atSite_mul, ← atSite_add, fold_atSite, fold_number]

theorem product_fold_exchange (x : X) :
    fold ((atSite x b₁)ᴴ * atSite x b₂ + (atSite x b₂)ᴴ * atSite x b₁) =
      atSite x (Matrix.diagonal ![0, 1, -1, 0]) := by
  rw [atSite_star, atSite_star, atSite_mul, atSite_mul, ← atSite_add, fold_atSite, fold_exchange]

abbrev PairOp := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

def atBond (x y : X) (A : PairOp) : Op X := fun p q =>
  A (p x, p y) (q x, q y) * ∏ z ∈ (Finset.univ.erase x).erase y, (1 : Rung) (p z) (q z)

theorem atBond_kronecker (x y : X) (h : x ≠ y) (A B : Rung) :
    atSite x A * atSite y B = atBond x y (A ⊗ₖ B) := by
  simp only [atSite, tensorAll_mul]
  ext p q
  unfold tensorAll atBond
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ y⟩)]
  simp only [Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm,
    mul_one, one_mul, Matrix.kronecker_apply, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun z hz => ?_
  have hy := Finset.ne_of_mem_erase hz
  have hx := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
  simp [Function.update_of_ne hx, Function.update_of_ne hy]

theorem atBond_add (x y : X) (A B : PairOp) :
    atBond x y (A + B) = atBond x y A + atBond x y B := by
  ext p q
  simp [atBond, Matrix.add_apply, add_mul]

theorem atBond_sub (x y : X) (A B : PairOp) :
    atBond x y (A - B) = atBond x y A - atBond x y B := by
  ext p q
  simp [atBond, Matrix.sub_apply, sub_mul]

theorem fold_atBond (x y : X) (h : x ≠ y) (A B : Rung) :
    fold (atBond x y (A ⊗ₖ B)) = atBond x y
      ((basis ⊗ₖ basis)ᴴ * (A ⊗ₖ B) * (basis ⊗ₖ basis)) := by
  rw [← atBond_kronecker x y h, fold_mul, fold_atSite, fold_atSite, atBond_kronecker x y h,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem product_fold_hop_sum (x y : X) (h : x ≠ y) :
    fold ((atSite x b₁)ᴴ * atSite y b₁ + (atSite x b₂)ᴴ * atSite y b₂) =
      (atSite x cLadder)ᴴ * atSite y cLadder + (atSite x sLadder)ᴴ * atSite y sLadder := by
  simp only [atSite_star, atBond_kronecker x y h, ← atBond_add]
  rw [atBond_add, fold_add, fold_atBond x y h, fold_atBond x y h, ← atBond_add]
  rw [← add_mul, ← mul_add, fold_hop_sum]

theorem product_fold_hop_cross (x y : X) (h : x ≠ y) :
    fold ((atSite x b₁)ᴴ * atSite y b₂ + (atSite x b₂)ᴴ * atSite y b₁) =
      (atSite x cLadder)ᴴ * atSite y cLadder - (atSite x sLadder)ᴴ * atSite y sLadder := by
  simp only [atSite_star, atBond_kronecker x y h, ← atBond_add, ← atBond_sub]
  rw [atBond_add, fold_add, fold_atBond x y h, fold_atBond x y h, ← atBond_add]
  rw [← add_mul, ← mul_add, fold_hop_cross]

#print axioms productBasis_left
#print axioms productBasis_right
#print axioms fold_atSite
#print axioms atSite_apply
#print axioms product_fold_c
#print axioms product_fold_s
#print axioms product_fold_number
#print axioms product_fold_exchange
#print axioms product_fold_hop_sum
#print axioms product_fold_hop_cross

end Bec.ProductFold
