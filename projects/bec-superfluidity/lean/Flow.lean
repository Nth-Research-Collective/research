import FoldMap

/-! The flow inequality for hard-core sites (Proposition 3.1). -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Flow

open LocalFold ProductFold OccupationFold BondSupport SiteAlgebra Cone Kernel TraceDerivatives
  Gibbs PhysicalPhase Pairing FoldMap GibbsPath

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The trace against a fixed left factor, as a linear map. -/
def lin {n : Type*} [Fintype n] (K : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ K)

theorem lin_apply {n : Type*} [Fintype n] (K T : Matrix n n ℂ) : lin K T = trace (K * T) := rfl

omit [DecidableEq X] in
theorem sum_rot (f : X → X → X → ℂ) :
    ∑ x, ∑ y, ∑ u, f x y u = ∑ u, ∑ x, ∑ y, f x y u := by
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

section

variable (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (a : X → X → ℝ) (j : X → X → X → ℝ)

/-- The real current and the second-order hopping. -/
def J₁ : Challenge.Op X := hops fun x y => w x y * a x y
def J₂ : Challenge.Op X := hops fun x y => w x y * a x y ^ 2

/-- One auxiliary bond. -/
def aux (x y : X) : DoubleOp X := (1 / 2 : ℂ) • antiComm (anchorOp w v β j x y) (cross x y)

def W : DoubleOp X := ∑ x, ∑ y, (w x y : ℂ) • aux w v β j x y
def W₁ : DoubleOp X := ∑ x, ∑ y, ((w x y * a x y : ℝ) : ℂ) • aux w v β j x y
def W₂ : DoubleOp X := ∑ x, ∑ y, (w x y : ℂ) • ((1 / 4 : ℂ) •
  antiComm (anchorOp w v β j x y) (antiComm (anchorOp w v β j x y) (doubleHop x y)))

theorem aux_eq (x y : X) : aux w v β j x y =
    ∑ u, (coef w v β j u x y : ℂ) • ((1 / 2 : ℂ) • antiComm (exchange u) (cross x y)) := by
  unfold aux
  rw [anchorOp_eq]
  simp only [antiComm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  exact Finset.sum_congr rfl fun u _ => smul_comm _ _ _

variable {w β a j}
variable (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (hd : ∀ x, w x x = 0)
  (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
  (ha : IsAntisymm a) (hj : ∀ u, IsAntisymm (j u))
  (hsupp : ∀ u x y, w x y = 0 → j u x y = 0) (hdiv : ∀ u x, ∑ y, j u x y = 0)

include hs ha in
theorem J₁_transpose : (J₁ w a)ᵀ = -J₁ w a := by
  unfold J₁
  rw [hops_transpose]
  unfold hops
  simp only [← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hs y x, ha x y]
  push_cast
  ring_nf

include hj hdiv in
theorem div_left (u y : X) : ∑ x, j u x y = 0 := by
  have h : ∀ x, j u x y = -j u y x := fun x => hj u y x
  simp only [h, Finset.sum_neg_distrib, hdiv, neg_zero]

include hb hw hs hd hc ha hj hsupp hdiv in
/-- The mixed current term cancels against the flow. -/
theorem mixed_zero : pair (double (gen w v β)) (double (J₁ w a)) (W w v β j) = 0 := by
  have hM := gen_transpose w v β hs
  have hJ := J₁_transpose hs ha
  have hpair (x y : X) : (w x y : ℂ) * pair (double (gen w v β)) (double (J₁ w a)) (aux w v β j x y) =
      ∑ u, (2 * Z w v β : ℂ) * ((j u x y : ℂ) * (E (gen w v β) (J₁ w a) u y / symmCorr w v β y u) +
        (j u x y : ℂ) * (E (gen w v β) (J₁ w a) x u / symmCorr w v β x u)) := by
    rw [aux_eq]
    change _ * lin _ _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul]
    change _ * (_ • pair _ _ _) = _
    rw [pair_exchange hM hJ (charge_gen w v β) (charge_hops _), symm_sum v hb.le hw,
      symm_sum v hb.le hw, symmCorr_symm v hb.le hw hs u y]
    by_cases h : w x y = 0
    · simp [h, hsupp u x y h]
    have h₁ : (symmCorr w v β x u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (symmCorr_pos v hb hw hd hc x u).ne'
    have h₂ : (symmCorr w v β y u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (symmCorr_pos v hb hw hd hc y u).ne'
    have h₃ : (w x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    unfold coef
    push_cast
    rw [smul_eq_mul]
    field_simp
  have hlin : pair (double (gen w v β)) (double (J₁ w a)) (W w v β j) =
      ∑ x, ∑ y, (w x y : ℂ) * pair (double (gen w v β)) (double (J₁ w a)) (aux w v β j x y) := by
    change lin _ (W w v β j) = _
    unfold W
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hlin]
  simp only [hpair, ← Finset.mul_sum]
  rw [sum_rot]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h₁ : ∑ x, ∑ y, (j u x y : ℂ) * (E (gen w v β) (J₁ w a) u y / symmCorr w v β y u) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, div_left hj hdiv, Complex.ofReal_zero, zero_mul]
  have h₂ : ∀ x, (∑ y, (j u x y : ℂ)) = 0 := fun x => by
    rw [← Complex.ofReal_sum, hdiv, Complex.ofReal_zero]
  rw [h₁, zero_add]
  exact Finset.sum_eq_zero fun x _ => by rw [h₂, zero_mul]

include hb hw hs hd hc hsupp in
/-- The expectation of the mixed term is the flow pairing. -/
theorem mixed_value : trace (NormedSpace.exp (double (gen w v β)) * W₁ w v β a j) =
    ((2 * Z w v β ^ 2 * ∑ u, ∑ x, ∑ y, a x y * j u x y : ℝ) : ℂ) := by
  rw [double_exp]
  change lin (tensor _ _) (W₁ w v β a j) = _
  unfold W₁
  have hterm (x y : X) : lin (tensor (NormedSpace.exp (gen w v β)) (NormedSpace.exp (gen w v β)))
      (((w x y * a x y : ℝ) : ℂ) • aux w v β j x y) =
      ∑ u, ((2 * Z w v β ^ 2 * (a x y * j u x y) : ℝ) : ℂ) := by
    rw [map_smul, aux_eq, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : w x y = 0
    · simp [h, hsupp u x y h]
    have hxy : x ≠ y := by
      rintro rfl
      exact h (hd x)
    rw [map_smul, lin_apply, value_exchange v hb.le hw hs hxy u, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    have h₁ := (symmCorr_pos v hb hw hd hc x u).ne'
    have h₂ := (symmCorr_pos v hb hw hd hc y u).ne'
    unfold coef
    field_simp
  simp only [map_sum, hterm]
  rw [sum_rot]
  simp only [Finset.mul_sum, Complex.ofReal_sum]

end

end Bec.Flow

#print axioms Bec.Flow.mixed_zero
#print axioms Bec.Flow.mixed_value
