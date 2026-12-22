import Pairing

/-! The folded images of the operators in the second variation. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.FoldMap

open LocalFold ProductFold OccupationFold BondSupport SiteAlgebra Cone Kernel TraceDerivatives
  Gibbs PhysicalPhase Pairing

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Reindex two occupation copies and pass to the folded basis. -/
def psi : DoubleOp X →ₐ[ℂ] ProductFold.Op X :=
  (AlgHom.ofLinearMap foldL (map_one foldRing) (map_mul foldRing)).comp
    (toRung : DoubleOp X ≃ₐ[ℂ] ProductFold.Op X).toAlgHom

theorem psi_apply (T : DoubleOp X) : psi T = fold (toRung T) := rfl

theorem psi_double (H : Challenge.Op X) : psi (double H) = foldedDouble H := rfl

theorem trace_psi (T : DoubleOp X) : trace (psi T) = trace T := by
  rw [psi_apply]
  have h₁ : trace (fold (toRung T)) = trace (toRung T) := by
    change trace (productBasisᴴ * toRung T * productBasis) = _
    rw [Matrix.trace_mul_comm, ← mul_assoc, productBasis_right, one_mul]
  rw [h₁]
  change (∑ p : Spin X, T ((occupationIndex X).symm p) ((occupationIndex X).symm p)) = _
  exact (occupationIndex X).symm.sum_comp fun p => T p p

theorem toRung_left (A : Challenge.Op X) : toRung (tensor A 1) = emb A := rfl

theorem toRung_cross (x y : X) : toRung (cross x y) =
    (atSite x b₁)ᴴ * atSite y b₂ + (atSite x b₂)ᴴ * atSite y b₁ := by
  have h₁ : tensor (annihilate x)ᴴ (annihilate y) =
      (tensor (annihilate x) 1)ᴴ * tensor 1 (annihilate y) := by
    have : (tensor (annihilate x) (1 : Challenge.Op X))ᴴ = tensor (annihilate x)ᴴ 1 := by
      change (annihilate x ⊗ₖ (1 : Challenge.Op X))ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rfl
    rw [this, tensor_mul, mul_one, one_mul]
  have h₂ : tensor (annihilate y) (annihilate x)ᴴ =
      (tensor 1 (annihilate x))ᴴ * tensor (annihilate y) 1 := by
    have : (tensor (1 : Challenge.Op X) (annihilate x))ᴴ = tensor 1 (annihilate x)ᴴ := by
      change ((1 : Challenge.Op X) ⊗ₖ annihilate x)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rfl
    rw [this, tensor_mul, mul_one, one_mul]
  unfold cross
  rw [h₁, h₂, map_add, map_mul, map_mul, toRung_star, toRung_star, reindex_b₁, reindex_b₁,
    reindex_b₂, reindex_b₂]

theorem psi_cross {x y : X} (h : x ≠ y) :
    psi (cross x y) = bond (false, x, y) - bond (true, x, y) := by
  rw [psi_apply, toRung_cross, product_fold_hop_cross x y h]
  simp [bond, ladder, h, atSite_star, atBond_kronecker x y h]

theorem psi_hop {x y : X} (h : x ≠ y) :
    psi (doubleHop x y) = bond (false, x, y) + bond (true, x, y) := foldedDouble_hop x y h

theorem atSite_diagonal (x : X) (d : Fin 4 → ℂ) :
    atSite x (Matrix.diagonal d) = Matrix.diagonal fun p : Spin X => d (p x) := by
  ext p q
  rw [atSite_apply]
  by_cases he : p = q
  · subst q
    simp
  · rw [Matrix.diagonal_apply_ne _ he]
    have hd : ∃ z, p z ≠ q z := by simpa [funext_iff] using he
    obtain ⟨z, hz⟩ := hd
    by_cases hzx : z = x
    · subst z
      rw [Matrix.diagonal_apply_ne _ hz, zero_mul]
    · have hm : z ∈ Finset.univ.erase x := by simp [hzx]
      rw [Finset.prod_eq_zero (f := fun z => (1 : Rung) (p z) (q z)) hm (Matrix.one_apply_ne hz),
        mul_zero]

/-- The values of the exchange operator in the folded basis. -/
def mval : Fin 4 → ℝ := ![0, 1, -1, 0]

theorem mval_abs (i : Fin 4) : |mval i| ≤ 1 := by
  fin_cases i <;> simp [mval]

theorem psi_exchange (u : X) :
    psi (exchange u) = Matrix.diagonal fun p : Spin X => (mval (p u) : ℂ) := by
  rw [exchange_eq, psi_apply, toRung_cross, product_fold_exchange, atSite_diagonal]
  congr 1
  funext p
  generalize p u = i
  fin_cases i <;> simp [mval]

variable (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (j : X → X → X → ℝ)

/-- The coefficient of an anchor. -/
def coef (u x y : X) : ℝ := j u x y / (w x y * symmCorr w v β x u * symmCorr w v β y u)

theorem anchorOp_eq (x y : X) :
    anchorOp w v β j x y = ∑ u, (coef w v β j u x y : ℂ) • exchange u := rfl

/-- The value of the anchor operator in the folded basis. -/
def bval (x y : X) (p : Spin X) : ℝ := ∑ u, coef w v β j u x y * mval (p u)

theorem psi_anchor (x y : X) : psi (anchorOp w v β j x y) =
    Matrix.diagonal fun p : Spin X => (bval w v β j x y p : ℂ) := by
  rw [anchorOp_eq, map_sum]
  simp only [map_smul, psi_exchange]
  ext p q
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases h : p = q
  · simp only [if_pos h, smul_eq_mul, bval]
    push_cast
    rfl
  · simp [h]

theorem psi_anti (S T : DoubleOp X) : psi (antiComm S T) = psi S * psi T + psi T * psi S := by
  rw [antiComm, map_add, map_mul, map_mul]

/-- The midpoint of the anchor values. -/
def mid (x y : X) (p q : Spin X) : ℝ := (bval w v β j x y p + bval w v β j x y q) / 2

theorem psi_half (x y : X) (T : DoubleOp X) (p q : Spin X) :
    psi ((1 / 2 : ℂ) • antiComm (anchorOp w v β j x y) T) p q =
      (mid w v β j x y p q : ℂ) * psi T p q := by
  rw [map_smul, psi_anti, psi_anchor, Matrix.smul_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, mid, smul_eq_mul]
  push_cast
  ring

theorem psi_quarter (x y : X) (T : DoubleOp X) (p q : Spin X) :
    psi ((1 / 4 : ℂ) • antiComm (anchorOp w v β j x y) (antiComm (anchorOp w v β j x y) T)) p q =
      ((mid w v β j x y p q ^ 2 : ℝ) : ℂ) * psi T p q := by
  have h : (1 / 4 : ℂ) • antiComm (anchorOp w v β j x y) (antiComm (anchorOp w v β j x y) T) =
      (1 / 2 : ℂ) • antiComm (anchorOp w v β j x y)
        ((1 / 2 : ℂ) • antiComm (anchorOp w v β j x y) T) := by
    simp only [antiComm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← smul_add]
    norm_num
  rw [h, psi_half, psi_half]
  push_cast
  ring

end Bec.FoldMap

#print axioms Bec.FoldMap.psi_cross
#print axioms Bec.FoldMap.psi_quarter
#print axioms Bec.FoldMap.trace_psi
