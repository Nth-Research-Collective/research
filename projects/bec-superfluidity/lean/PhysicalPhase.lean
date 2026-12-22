import OccupationFold
import BondSupport

/-! The tagged phase generator agrees with the doubled physical Hamiltonian. -/

noncomputable section

open scoped BigOperators Matrix Kronecker Matrix.Norms.Operator

namespace Bec.PhysicalPhase

open LocalFold ProductFold OccupationFold BondSupport

variable {X : Type} [Fintype X] [DecidableEq X]

def double : Challenge.Op X →ₗ[ℂ] Challenge.DoubleOp X where
  toFun H := H ⊗ₖ 1 + 1 ⊗ₖ H
  map_add' A B := by rw [Matrix.add_kronecker, Matrix.kronecker_add]; abel
  map_smul' r H := by simp [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]

omit [DecidableEq X] in
theorem double_apply (H : Challenge.Op X) : double H = H ⊗ₖ 1 + 1 ⊗ₖ H := rfl

def foldL : ProductFold.Op X →ₗ[ℂ] ProductFold.Op X where
  toFun := fold
  map_add' := fold_add
  map_smul' r P := by simp [fold]

def foldedDouble : Challenge.Op X →ₗ[ℂ] ProductFold.Op X :=
  foldL.comp (toRung.toLinearMap.comp double)

theorem foldedDouble_hop (x y : X) (h : x ≠ y) :
    foldedDouble (Challenge.hop x y) = bond (false, x, y) + bond (true, x, y) := by
  change fold (toRung (Challenge.doubleHop x y)) = _
  rw [fold_physical_hop x y h]
  simp [bond, ladder, h, atSite_star, atBond_kronecker x y h]

private theorem local_height (i : Fin 4) : (![0, 1, 1, 2] : Fin 4 → ℂ) i = (height i : ℂ) := by
  fin_cases i <;> norm_num [height]

theorem foldedDouble_number (x : X) (p q : Spin X) :
    foldedDouble (Challenge.hop x x) p q = if p = q then (height (p x) : ℂ) else 0 := by
  change fold (toRung (Challenge.doubleHop x x)) p q = _
  rw [fold_physical_number, atSite_apply]
  classical
  by_cases he : p = q
  · subst q
    simp [local_height]
  have hd : ∃ z, p z ≠ q z := by simpa [funext_iff] using he
  obtain ⟨z, hz⟩ := hd
  by_cases hzx : z = x
  · subst z
    simp [Matrix.diagonal_apply_ne _ hz, he]
  · have hzmem : z ∈ Finset.univ.erase x := by simp [hzx]
    rw [Finset.prod_eq_zero (f := fun z => (1 : Rung) (p z) (q z)) hzmem
      (Matrix.one_apply_ne hz)]
    simp [he]

def siteDiagonal (v : X → ℝ) (β : ℝ) (p : Spin X) : ℝ :=
  -β * ∑ x, v x * (height (p x) : ℝ)

theorem physicalGenerator (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ)
    (β s : ℝ) (hw : ∀ x, w x x = 0) :
    (-β : ℂ) • foldedDouble (Challenge.hamiltonian w v a s) =
      taggedTwist (siteDiagonal v β) (fun t => β * w t.2.1 t.2.2)
        (fun t _ _ => s * a t.2.1 t.2.2) := by
  ext p q
  simp only [Challenge.hamiltonian, map_add, map_neg, map_sum, LinearMap.map_smul,
    Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply]
  unfold taggedTwist siteDiagonal
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  push_cast
  simp only [smul_eq_mul, mul_add, mul_neg, neg_mul, neg_neg]
  rw [add_comm]
  congr 1
  · simp only [foldedDouble_number]
    by_cases h : p = q <;> simp [h]
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x = y
    · subst y
      simp [hw]
    · rw [foldedDouble_hop x y h, Matrix.add_apply]
      ring

#print axioms physicalGenerator

def leftK : Challenge.Op X →+* Challenge.DoubleOp X where
  toFun A := A ⊗ₖ 1
  map_zero' := Matrix.zero_kronecker _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]

def rightK : Challenge.Op X →+* Challenge.DoubleOp X where
  toFun A := 1 ⊗ₖ A
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]

theorem double_exp (H : Challenge.Op X) :
    NormedSpace.exp (double H) = NormedSpace.exp H ⊗ₖ NormedSpace.exp H := by
  have hleft : Continuous (leftK : Challenge.Op X → Challenge.DoubleOp X) := by
    apply continuous_matrix
    intro p q
    change Continuous fun A : Challenge.Op X => A p.1 q.1 * (1 : Challenge.Op X) p.2 q.2
    exact (continuous_apply_apply _ _).mul continuous_const
  have hright : Continuous (rightK : Challenge.Op X → Challenge.DoubleOp X) := by
    apply continuous_matrix
    intro p q
    change Continuous fun A : Challenge.Op X => (1 : Challenge.Op X) p.1 q.1 * A p.2 q.2
    exact continuous_const.mul (continuous_apply_apply _ _)
  have hcomm : Commute (leftK H) (rightK H) := by
    change (H ⊗ₖ 1) * (1 ⊗ₖ H) = (1 ⊗ₖ H) * (H ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  change NormedSpace.exp (leftK H + rightK H) = _
  calc
    _ = NormedSpace.exp (leftK H) * NormedSpace.exp (rightK H) :=
      NormedSpace.exp_add_of_commute hcomm
    _ = leftK (NormedSpace.exp H) * rightK (NormedSpace.exp H) :=
      congrArg₂ (· * ·) (NormedSpace.map_exp leftK hleft H).symm
        (NormedSpace.map_exp rightK hright H).symm
    _ = _ := by
      change (_ ⊗ₖ 1) * (1 ⊗ₖ _) = _
      rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]

def foldRing : ProductFold.Op X →+* ProductFold.Op X where
  toFun := fold
  map_zero' := by simp [fold]
  map_one' := by simpa [fold] using (productBasis_left : _ = (1 : ProductFold.Op X))
  map_add' := fold_add
  map_mul' := fold_mul

theorem folded_trace_exp (H : Challenge.Op X) :
    Matrix.trace (NormedSpace.exp (foldedDouble H)) =
      (Matrix.trace (NormedSpace.exp H)) ^ 2 := by
  have hfold : Continuous (foldRing : ProductFold.Op X → ProductFold.Op X) := by
    change Continuous fun P : ProductFold.Op X => productBasisᴴ * P * productBasis
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hreindex : Continuous (toRung : Challenge.DoubleOp X → ProductFold.Op X) := by
    apply continuous_matrix
    intro p q
    exact continuous_apply_apply ((occupationIndex X).symm p) ((occupationIndex X).symm q)
  change Matrix.trace (NormedSpace.exp (foldRing (toRung (double H)))) = _
  have htraceFold (A : ProductFold.Op X) : Matrix.trace (foldRing A) = Matrix.trace A := by
    change Matrix.trace (productBasisᴴ * A * productBasis) = _
    rw [Matrix.trace_mul_comm, ← mul_assoc, productBasis_right, one_mul]
  have htraceRung (A : Challenge.DoubleOp X) : Matrix.trace (toRung A) = Matrix.trace A := by
    change (∑ p : Spin X, A ((occupationIndex X).symm p) ((occupationIndex X).symm p)) = _
    exact (occupationIndex X).symm.sum_comp fun p => A p p
  calc
    _ = Matrix.trace (foldRing (NormedSpace.exp (toRung (double H)))) :=
      congrArg Matrix.trace (NormedSpace.map_exp foldRing hfold _).symm
    _ = Matrix.trace (NormedSpace.exp (toRung (double H))) := htraceFold _
    _ = Matrix.trace (toRung (NormedSpace.exp (double H))) :=
      congrArg Matrix.trace (NormedSpace.map_exp toRung hreindex _).symm
    _ = Matrix.trace (NormedSpace.exp (double H)) := htraceRung _
    _ = _ := by
      have hh := congrArg Matrix.trace (double_exp H)
      rw [Matrix.trace_kronecker] at hh
      simpa [pow_two] using hh

theorem tagged_physical_trace (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ)
    (β s : ℝ) (hw : ∀ x, w x x = 0) :
    Matrix.trace (NormedSpace.exp
      (taggedTwist (siteDiagonal v β) (fun t => β * w t.2.1 t.2.2)
        (fun t _ _ => s * a t.2.1 t.2.2))) =
      (Matrix.trace (Challenge.heat (Challenge.hamiltonian w v a s) β)) ^ 2 := by
  rw [← physicalGenerator w v a β s hw, ← LinearMap.map_smul, folded_trace_exp]
  rfl

#print axioms double_exp
#print axioms tagged_physical_trace

theorem generator_trace (d : Spin X → ℝ) (w : Tag X → ℝ) :
    Matrix.trace (NormedSpace.exp (generator d w)) =
      (Matrix.trace (NormedSpace.exp (taggedTwist d w (fun _ _ _ => 0)))).re := by
  let f : Matrix (Spin X) (Spin X) ℝ →+* ProductFold.Op X :=
    (algebraMap ℝ ℂ).mapMatrix
  have hf : Continuous f := by
    apply continuous_matrix
    intro p q
    exact Complex.continuous_ofReal.comp (continuous_apply_apply p q)
  have hm : taggedTwist d w (fun _ _ _ => 0) = f (generator d w) := by
    rw [taggedTwist_eq_phaseTwist]
    ext p q
    have hz : entryPhase (fun (_ : Tag X) _ _ => 0) p q = 0 := by
      unfold entryPhase
      split <;> rfl
    change phaseTwist (generator d w) (entryPhase (fun _ _ _ => 0)) p q =
      (generator d w p q : ℂ)
    simp [phaseTwist, hz]
  rw [hm]
  calc
    _ = (Matrix.trace (f (NormedSpace.exp (generator d w)))).re := by
      simp [Matrix.trace, f, RingHom.mapMatrix_apply]
    _ = _ := congrArg (fun A : ProductFold.Op X => (Matrix.trace A).re)
      (NormedSpace.map_exp f hf _)

/-- Comparison with the exact physical two-copy partition trace at zero twist. -/
theorem physical_trace_bound (w : X → X → ℝ) (v : X → ℝ) (β : ℝ)
    (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hdiag : ∀ x, w x x = 0)
    (θ : Tag X → Spin X → Spin X → ℝ) :
    (Matrix.trace (NormedSpace.exp
      (taggedTwist (siteDiagonal v β) (fun t => β * w t.2.1 t.2.2) θ))).re ≤
      ((Matrix.trace (Challenge.heat (Challenge.hamiltonian w v (fun _ _ => 0) 0) β)) ^ 2).re := by
  refine (taggedTwist_trace_le _ _ (fun t => mul_nonneg hb (hw _ _)) _).trans_eq ?_
  rw [generator_trace]
  simpa only [zero_mul] using
    congrArg Complex.re (tagged_physical_trace w v (fun _ _ => 0) β 0 hdiag)

#print axioms physical_trace_bound

end Bec.PhysicalPhase
