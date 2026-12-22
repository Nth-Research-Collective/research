import Flow

/-! Assembly of the flow inequality from the second variation of the tagged trace. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Flow

open LocalFold ProductFold OccupationFold BondSupport SiteAlgebra Cone Kernel TraceDerivatives
  Gibbs PhysicalPhase Pairing FoldMap GibbsPath

variable {X : Type} [Fintype X] [DecidableEq X]

section

variable (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (a : X → X → ℝ) (j : X → X → X → ℝ)

/-- Opposite signs for the two folded channels. -/
def sgn (s : Bool) : ℝ := if s then -1 else 1

/-- The physical phase plus `r` times the opposite occupation-dependent phase. -/
def θ (r : ℝ) (t : Tag X) (p q : Spin X) : ℝ :=
  a t.2.1 t.2.2 + r * (sgn t.1 * mid w v β j t.2.1 t.2.2 p q)

def wt (t : Tag X) : ℝ := β * w t.2.1 t.2.2

theorem psi_sum (c : X → X → ℂ) (T : X → X → DoubleOp X) (p q : Spin X) :
    psi (∑ x, ∑ y, c x y • T x y) p q = ∑ x, ∑ y, c x y * psi (T x y) p q := by
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem double_hops (c : X → X → ℝ) :
    double (hops c) = ∑ x, ∑ y, (c x y : ℂ) • doubleHop x y := by
  unfold hops
  simp only [map_sum, map_smul]
  rfl

theorem phase_zero (c : ℝ) : phase c 0 = 1 := by simp [phase]

variable {w}

theorem jet_one (hd : ∀ x, w x x = 0) (r : ℝ) :
    phaseJet (taggedHopping (wt w β)) (θ w v β a j r) 1 0 =
      psi ((β * Complex.I : ℂ) • (double (J₁ w a) + (r : ℂ) • W w v β j)) := by
  ext p q
  rw [map_smul, map_add, map_smul, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, J₁,
    double_hops, psi_sum, W, psi_sum]
  unfold phaseJet taggedHopping
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, phase_zero, mul_one, pow_one, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst y
    simp [wt, hd]
  rw [psi_hop h, aux, psi_half, psi_cross h, Matrix.add_apply, Matrix.sub_apply]
  simp only [wt, θ, sgn, if_true, Bool.false_eq_true, if_false]
  push_cast
  ring

theorem jet_two (hd : ∀ x, w x x = 0) (r : ℝ) :
    phaseJet (taggedHopping (wt w β)) (θ w v β a j r) 2 0 =
      psi ((-β : ℂ) • (double (J₂ w a) + (2 * r : ℂ) • W₁ w v β a j + (r ^ 2 : ℂ) • W₂ w v β j)) := by
  ext p q
  rw [map_smul, map_add, map_add, map_smul, map_smul, Matrix.smul_apply, Matrix.add_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, J₂, double_hops, psi_sum, W₁, psi_sum,
    W₂, psi_sum]
  unfold phaseJet taggedHopping
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, phase_zero, mul_one, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst y
    simp [wt, hd]
  rw [psi_quarter, psi_hop h, aux, psi_half, psi_cross h, Matrix.add_apply, Matrix.sub_apply]
  simp only [wt, θ, sgn, mul_pow, Complex.I_sq, if_true, Bool.false_eq_true, if_false]
  push_cast
  ring

theorem tagged_zero (hd : ∀ x, w x x = 0) (r : ℝ) :
    taggedTwist (siteDiagonal v β) (wt w β) (fun t p q => 0 * θ w v β a j r t p q) =
      psi (double (gen w v β)) := by
  have h := physicalGenerator w v (fun _ _ => 0) β 0 hd
  simp only [zero_mul, mul_zero] at h ⊢
  rw [psi_double, gen, map_smul, h]
  rfl

/-- The second variation of the tagged trace in physical operators. -/
theorem second_variation (hd : ∀ x, w x x = 0) (r : ℝ) :
    HasDerivAt (deriv (taggedPartition (siteDiagonal v β) (wt w β) (θ w v β a j r)))
      (trace (NormedSpace.exp (double (gen w v β)) *
          ((-β : ℂ) • (double (J₂ w a) + (2 * r : ℂ) • W₁ w v β a j + (r ^ 2 : ℂ) • W₂ w v β j))) +
        pair (double (gen w v β)) ((β * Complex.I : ℂ) • (double (J₁ w a) + (r : ℂ) • W w v β j))
          ((β * Complex.I : ℂ) • (double (J₁ w a) + (r : ℂ) • W w v β j))).re 0 := by
  have h := hasDerivAt_deriv_taggedPartition (siteDiagonal v β) (wt w β) (θ w v β a j r) 0
  dsimp only at h
  rw [tagged_zero v β a j hd r, jet_one v β a j hd r, jet_two v β a j hd r] at h
  convert h using 1
  have hψ : Continuous (psi : DoubleOp X → ProductFold.Op X) :=
    (psi : DoubleOp X →ₐ[ℂ] ProductFold.Op X).toLinearMap.continuous_of_finiteDimensional
  have he (T : DoubleOp X) : NormedSpace.exp (psi T) = psi (NormedSpace.exp T) :=
    (NormedSpace.map_exp (psi : DoubleOp X →ₐ[ℂ] ProductFold.Op X).toRingHom hψ T).symm
  have hk (A Y : DoubleOp X) : kernel (psi A) (psi A) (psi Y) = psi (kernel A A Y) :=
    (map_kernel ((psi : DoubleOp X →ₐ[ℂ] ProductFold.Op X).restrictScalars ℝ) A Y).symm
  rw [he, hk, realTrace_apply, ← map_mul, ← map_mul, ← map_add, trace_psi, trace_add]
  rfl

end

section Curvature

variable {w : X → X → ℝ} (v : X → ℝ) {β : ℝ} {a : X → X → ℝ}

theorem hamiltonian_zero (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) :
    hamiltonian w v a 0 = hamiltonian w v (fun _ _ => 0) 0 := by simp [hamiltonian]

theorem physical_jet (w : X → X → ℝ) (β : ℝ) (a : X → X → ℝ) :
    phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 1 0 = (β * Complex.I : ℂ) • J₁ w a ∧
      phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 2 0 = (-β : ℂ) • J₂ w a := by
  constructor <;> ext p q <;>
    simp only [phaseJet, physicalK, J₁, J₂, hops, phase_zero, Fintype.sum_prod_type,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, mul_one, pow_one,
      mul_pow, Complex.I_sq] <;>
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_ <;>
    push_cast <;> ring

/-- The curvature as an expectation plus a Duhamel pairing. -/
theorem curvature_eq (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (ha : IsAntisymm a) :
    curvature w v a β = (trace (NormedSpace.exp (gen w v β) * J₂ w a) +
      (β : ℂ) * pair (gen w v β) (J₁ w a) (J₁ w a)).re / Z w v β := by
  have hZ := trace_exp_eq v hb.le hw
  have hp : partition w v a β 0 = Z w v β := by
    unfold partition Z
    rw [hamiltonian_zero]
    rfl
  have hg : (-β : ℂ) • hamiltonian w v a 0 = gen w v β := by rw [hamiltonian_zero]; rfl
  have hJ : trace (NormedSpace.exp (gen w v β) * J₁ w a) = 0 := by
    have h : trace (NormedSpace.exp (gen w v β) * J₁ w a) =
        -trace (NormedSpace.exp (gen w v β) * J₁ w a) := by
      conv_lhs => rw [← Matrix.trace_transpose, Matrix.transpose_mul, J₁_transpose hs ha,
        ← Matrix.exp_transpose, gen_transpose w v β hs, Matrix.trace_mul_comm]
      rw [mul_neg, trace_neg]
    exact self_eq_neg.mp h
  have h₀ : deriv (partition w v a β) 0 = 0 := by
    have h := (hasDerivAt_partition w v a β 0).deriv
    rw [h, (physical_jet w β a).1, hg, realTrace_apply, Matrix.mul_smul, trace_smul, hJ, smul_zero,
      Complex.zero_re]
  have h := curvature_of_stationary w v a β (by rw [hp]; exact hZ.2.ne') h₀
  dsimp only at h
  rw [h, (physical_jet w β a).1, (physical_jet w β a).2, hg, hp, realTrace_apply, trace_add]
  change -(1 / β) * ((trace _ + pair _ _ _).re / _) = _
  rw [pair_smul_left, pair_smul_right, Matrix.mul_smul, trace_smul]
  have hI : (β * Complex.I : ℂ) * ((β * Complex.I : ℂ) * pair (gen w v β) (J₁ w a) (J₁ w a)) =
      (-β : ℂ) * ((β : ℂ) * pair (gen w v β) (J₁ w a) (J₁ w a)) := by
    linear_combination (β : ℂ) ^ 2 * pair (gen w v β) (J₁ w a) (J₁ w a) * Complex.I_sq
  rw [hI, smul_eq_mul, ← mul_add, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  field_simp

end Curvature

section Main

variable {w : X → X → ℝ} (v : X → ℝ) {β : ℝ} {a : X → X → ℝ} {j : X → X → X → ℝ}

theorem tensor_star (S T : Challenge.Op X) : (tensor S T)ᴴ = tensor Sᴴ Tᴴ :=
  Matrix.conjTranspose_kronecker S T

theorem cross_star (x y : X) : (cross x y)ᴴ = cross y x := by
  unfold cross
  rw [Matrix.conjTranspose_add, tensor_star, tensor_star, Matrix.conjTranspose_conjTranspose,
    add_comm]

theorem anchor_star (x y : X) : (anchorOp w v β j x y)ᴴ = anchorOp w v β j x y := by
  rw [anchorOp_eq, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.conjTranspose_smul, exchange_eq, cross_star]
  congr 1
  exact Complex.conj_ofReal _

theorem aux_star (hs : ∀ x y, w x y = w y x) (hj : ∀ u, IsAntisymm (j u)) (x y : X) :
    (aux w v β j x y)ᴴ = -aux w v β j y x := by
  have h : anchorOp w v β j y x = -anchorOp w v β j x y := by
    rw [anchorOp_eq, anchorOp_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← neg_smul]
    congr 1
    unfold coef
    rw [hj u x y, hs y x, mul_right_comm]
    push_cast
    ring
  unfold aux
  rw [h, Matrix.conjTranspose_smul]
  unfold antiComm
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, anchor_star,
    cross_star, neg_mul, mul_neg, ← neg_add, smul_neg, neg_neg, add_comm]
  congr 1
  simp

theorem W_star (hs : ∀ x y, w x y = w y x) (hj : ∀ u, IsAntisymm (j u)) :
    (W w v β j)ᴴ = -W w v β j := by
  unfold W
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, aux_star v hs hj, smul_neg,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hs y x]
  congr 1
  exact Complex.conj_ofReal _

theorem double_isHermitian {M : Challenge.Op X} (h : M.IsHermitian) : (double M).IsHermitian := by
  unfold Matrix.IsHermitian
  change (tensor M 1 + tensor 1 M)ᴴ = tensor M 1 + tensor 1 M
  rw [Matrix.conjTranspose_add, tensor_star, tensor_star, h.eq, Matrix.conjTranspose_one]

theorem flowCost_eq (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) :
    (trace (NormedSpace.exp (double (gen w v β)) * W₂ w v β j)).re =
      Z w v β ^ 2 * flowCost w v β j := by
  have hZ := trace_exp_eq v hb hw
  have hne := hZ.2.ne'
  rw [double_exp]
  change (lin (tensor _ _) (W₂ w v β j)).re = _
  unfold W₂ flowCost doubledExpect
  simp only [map_sum, map_smul, Complex.re_sum, Finset.mul_sum, smul_eq_mul, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [heat_eq, hZ.1, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  rw [← smul_eq_mul (1 / 4 : ℂ), ← map_smul, lin_apply]
  field_simp

/-- The second variation is a nonnegative quadratic polynomial in the auxiliary amplitude. -/
theorem flow_quadratic (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hd : ∀ x, w x x = 0) (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (ha : IsAntisymm a) (hj : ∀ u, IsAntisymm (j u))
    (hsupp : ∀ u x y, w x y = 0 → j u x y = 0) (hdiv : ∀ u x, ∑ y, j u x y = 0) (r : ℝ) :
    0 ≤ flowCost w v β j * (r * r) +
      (4 * ∑ u, ∑ x, ∑ y, a x y * j u x y) * r + 2 * curvature w v a β := by
  have hZ := trace_exp_eq v hb.le hw
  have hmax : ∀ s, taggedPartition (siteDiagonal v β) (wt w β) (θ w v β a j r) s ≤
      taggedPartition (siteDiagonal v β) (wt w β) (θ w v β a j r) 0 := by
    intro s
    refine (taggedTwist_trace_le _ _ (fun t => mul_nonneg hb.le (hw _ _)) _).trans_eq ?_
    rw [generator_trace]
    unfold taggedPartition
    simp only [zero_mul]
    rfl
  have h := second_deriv_nonpos hmax
    (fun s => (hasDerivAt_taggedPartition _ _ _ s).differentiableAt)
    (second_variation v β a j hd r)
  have hI : ((β : ℂ) * Complex.I) * ((β : ℂ) * Complex.I) = ((-(β * β) : ℝ) : ℂ) := by
    push_cast
    linear_combination (β : ℂ) ^ 2 * Complex.I_sq
  have hm := mixed_zero v hb hw hs hd hc ha hj hsupp hdiv
  have hcur := curvature_eq v hb hw hs ha
  have hWW := pair_self_nonpos (double_isHermitian (gen_isHermitian w v β hs))
    (W_star v (β := β) hs hj)
  rw [pair_smul_left, pair_smul_right, ← mul_assoc, hI, pair_add_left, pair_add_right,
    pair_add_right, pair_smul_left, pair_smul_left, pair_smul_right, pair_smul_right,
    pair_symm _ (W w v β j) (double (J₁ w a)), hm,
    pair_current (gen_transpose w v β hs) (J₁_transpose hs ha), Matrix.mul_smul, trace_smul,
    mul_add, mul_add, trace_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, trace_double, mixed_value v hb hw hs hd hc hsupp, hZ.1] at h
  have hW₂ := flowCost_eq v (j := j) hb.le hw
  set P := trace (NormedSpace.exp (gen w v β) * J₂ w a) with hP
  set Q := pair (gen w v β) (J₁ w a) (J₁ w a) with hQ
  set R := pair (double (gen w v β)) (W w v β j) (W w v β j) with hR
  set S := trace (NormedSpace.exp (double (gen w v β)) * W₂ w v β j) with hS
  set G := ∑ u, ∑ x, ∑ y, a x y * j u x y with hG
  set ζ := Z w v β with hζ
  have hcur' : curvature w v a β * ζ = P.re + β * Q.re := by
    rw [hcur, div_mul_cancel₀ _ hZ.2.ne']
    simp
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
    Complex.add_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, neg_zero, Complex.zero_re,
    Complex.zero_im, ← Complex.ofReal_pow] at h
  have hζ2 : 0 < ζ ^ 2 := pow_pos hZ.2 2
  have key : 0 ≤ β * (ζ ^ 2 * (flowCost w v β j * (r * r) + 4 * G * r + 2 * curvature w v a β)) := by
    have e : β * (ζ ^ 2 * (flowCost w v β j * (r * r) + 4 * G * r + 2 * curvature w v a β)) =
        β * (r ^ 2 * S.re + 4 * ζ ^ 2 * G * r + 2 * ζ * (P.re + β * Q.re)) := by
      rw [hW₂, ← hcur']
      ring
    rw [e]
    have hneg : 0 ≤ β * β * (r ^ 2 * -R.re) := by
      have : 0 ≤ -R.re := by linarith
      positivity
    nlinarith [h, hneg]
  exact (mul_nonneg_iff_of_pos_left hζ2).mp ((mul_nonneg_iff_of_pos_left hb).mp key)

/-- The curvature is nonnegative. -/
theorem curvature_nonneg (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hd : ∀ x, w x x = 0) (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (ha : IsAntisymm a) : 0 ≤ curvature w v a β := by
  have h := flow_quadratic v (j := fun _ _ _ => 0) hb hw hs hd hc ha (fun _ _ _ => by simp)
    (fun _ _ _ _ => rfl) (fun _ _ => by simp) 0
  simp only [mul_zero, zero_add] at h
  linarith

/-- The flow inequality without a lower bound on the number of sites. -/
theorem flow_inequality (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hd : ∀ x, w x x = 0) (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (ha : IsAntisymm a) (hj : ∀ u, IsAntisymm (j u))
    (hsupp : ∀ u x y, w x y = 0 → j u x y = 0) (hdiv : ∀ u x, ∑ y, j u x y = 0) :
    curvature w v a β * flowCost w v β j ≥ 2 * (∑ u, ∑ x, ∑ y, a x y * j u x y) ^ 2 := by
  have hdisc := discrim_le_zero (flow_quadratic v hb hw hs hd hc ha hj hsupp hdiv)
  unfold discrim at hdisc
  nlinarith [hdisc]

theorem folding : Challenge.folding := by
  intro X _ _ _ w v β hb hw hs hd hc a j ha hj hsupp hdiv
  exact flow_inequality v hb hw hs hd hc ha hj hsupp hdiv

end Main

end Bec.Flow

#print axioms Bec.Flow.second_variation
#print axioms Bec.Flow.curvature_eq
#print axioms Bec.Flow.folding
