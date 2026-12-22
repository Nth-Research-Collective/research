import Gibbs

/-! The mixed term of the doubled second variation, in the physical occupation space. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Pairing

open SiteAlgebra Cone Kernel TraceDerivatives Gibbs PhysicalPhase

section Bilinear

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unnormalized Duhamel pairing. -/
def pair (A Y W : Matrix n n ℂ) : ℂ := trace (kernel A A Y * W)

private theorem cont (A Y W : Matrix n n ℂ) :
    Continuous fun t : ℝ => trace (NormedSpace.exp (t • A) * Y * NormedSpace.exp ((1 - t) • A) * W) := by
  have hc : Continuous fun t : ℝ =>
      NormedSpace.exp (t • A) * Y * NormedSpace.exp ((1 - t) • A) * W := by fun_prop
  exact ((Matrix.traceLinearMap n ℝ ℂ).continuous_of_finiteDimensional).comp hc

theorem pair_add_left (A Y Y' W : Matrix n n ℂ) :
    pair A (Y + Y') W = pair A Y W + pair A Y' W := by
  unfold pair
  rw [trace_kernel, trace_kernel, trace_kernel, ← intervalIntegral.integral_add
    ((cont A Y W).intervalIntegrable 0 1) ((cont A Y' W).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [mul_add, add_mul, trace_add]

theorem pair_smul_left (A Y W : Matrix n n ℂ) (c : ℂ) : pair A (c • Y) W = c * pair A Y W := by
  unfold pair
  rw [trace_kernel, trace_kernel, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem pair_symm (A Y W : Matrix n n ℂ) : pair A Y W = pair A W Y := trace_kernel_symm A Y W

theorem pair_add_right (A Y W W' : Matrix n n ℂ) :
    pair A Y (W + W') = pair A Y W + pair A Y W' := by
  rw [pair_symm, pair_add_left, pair_symm A W, pair_symm A W']

theorem pair_smul_right (A Y W : Matrix n n ℂ) (c : ℂ) : pair A Y (c • W) = c * pair A Y W := by
  rw [pair_symm, pair_smul_left, pair_symm]

/-- The pairing is not positive on anti-self-adjoint matrices. -/
theorem pair_self_nonpos {A Y : Matrix n n ℂ} (hA : A.IsHermitian) (hY : Yᴴ = -Y) :
    (pair A Y Y).re ≤ 0 := by
  have h : (Complex.I • Y).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hY]
    simp
  have hn := trace_kernel_nonneg hA h
  change 0 ≤ (pair A (Complex.I • Y) (Complex.I • Y)).re at hn
  rw [pair_smul_left, pair_smul_right, ← mul_assoc, Complex.I_mul_I] at hn
  simpa using hn

end Bilinear

variable {X : Type} [Fintype X] [DecidableEq X]

theorem tensor_mul (S T S' T' : Challenge.Op X) :
    tensor S T * tensor S' T' = tensor (S * S') (T * T') :=
  (Matrix.mul_kronecker_mul S S' T T').symm

theorem trace_tensor (S T : Challenge.Op X) : trace (tensor S T) = trace S * trace T :=
  Matrix.trace_kronecker S T

/-- The operator that hops from `y` to `x` while it changes the copy. -/
def cross (x y : X) : DoubleOp X :=
  tensor (annihilate x)ᴴ (annihilate y) + tensor (annihilate y) (annihilate x)ᴴ

theorem exchange_eq (u : X) : exchange u = cross u u := rfl

theorem trace_charge {A T : Challenge.Op X} (hA : Charge 0 A) {k : ℤ} (hT : Charge k T)
    (hk : k ≠ 0) : trace (NormedSpace.exp A * T) = 0 :=
  (hA.exp.mul hT).trace_eq_zero (by simpa using hk)

/-- Only the terms that conserve both particle numbers contribute. -/
theorem pair_trace {A : Challenge.Op X} (hA : Charge 0 A) (u x y : X) :
    trace (tensor (NormedSpace.exp A) (NormedSpace.exp A) *
      ((1 / 2 : ℂ) • antiComm (exchange u) (cross x y))) =
      F A u y * Fr A x u + F A x u * Fr A u y := by
  have h₂ (a b : X) : trace (NormedSpace.exp A * ((annihilate a)ᴴ * (annihilate b)ᴴ)) = 0 :=
    trace_charge hA ((charge_annihilate a).star.mul (charge_annihilate b).star) (by norm_num)
  unfold antiComm exchange cross
  simp only [Matrix.mul_smul, trace_smul, mul_add, add_mul, trace_add, tensor_mul, trace_tensor,
    h₂, zero_mul, mul_zero, add_zero, zero_add]
  unfold F Fr hop
  rw [smul_eq_mul]
  ring

/-! ### Response of the pair to the current -/

theorem double_line (M J : Challenge.Op X) (s : ℝ) :
    double M + s • double J = double (M + s • J) := by
  have h : s • J = (s : ℂ) • J := (Complex.coe_smul s J).symm
  have h' : s • double J = (s : ℂ) • double J := (Complex.coe_smul s (double J)).symm
  rw [h, h', map_add, map_smul]

theorem hasDerivAt_double (M J : Challenge.Op X) (W : DoubleOp X) :
    HasDerivAt (fun s : ℝ => trace (tensor (NormedSpace.exp (M + s • J))
      (NormedSpace.exp (M + s • J)) * W)) (pair (double M) (double J) W) 0 := by
  have h := hasDerivAt_trace_line (double M) (double J) W
  have he : (fun s : ℝ => trace (NormedSpace.exp (double M + s • double J) * W)) =
      fun s : ℝ => trace (tensor (NormedSpace.exp (M + s • J)) (NormedSpace.exp (M + s • J)) * W) := by
    funext s
    rw [double_line, double_exp]
    rfl
  rw [he] at h
  exact h

section

variable {M J : Challenge.Op X} (hM : Mᵀ = M) (hJ : Jᵀ = -J) (cM : Charge 0 M) (cJ : Charge 0 J)

include hM hJ cM cJ

theorem pair_exchange (u x y : X) :
    pair (double M) (double J) ((1 / 2 : ℂ) • antiComm (exchange u) (cross x y)) =
      E M J u y * (F M x u + Fr M x u) + E M J x u * (F M u y + Fr M u y) := by
  have h := hasDerivAt_double M J ((1 / 2 : ℂ) • antiComm (exchange u) (cross x y))
  have he : (fun s : ℝ => trace (tensor (NormedSpace.exp (M + s • J)) (NormedSpace.exp (M + s • J)) *
      ((1 / 2 : ℂ) • antiComm (exchange u) (cross x y)))) = fun s : ℝ =>
      F (M + s • J) u y * Fr (M + s • J) x u + F (M + s • J) x u * Fr (M + s • J) u y :=
    funext fun s => pair_trace (cM.add (cJ.smul s)) u x y
  rw [he] at h
  have h' := ((hasDerivAt_F M J u y).mul (hasDerivAt_Fr hM hJ x u)).add
    ((hasDerivAt_F M J x u).mul (hasDerivAt_Fr hM hJ u y))
  have h'' := h.unique h'
  simp only [zero_smul, add_zero] at h''
  rw [h'']
  ring

omit cM cJ in
/-- The doubled response of the current itself. -/
theorem pair_current :
    pair (double M) (double J) (double J) = 2 * trace (NormedSpace.exp M) * pair M J J := by
  have h := hasDerivAt_double M J (double J)
  have he : (fun s : ℝ => trace (tensor (NormedSpace.exp (M + s • J)) (NormedSpace.exp (M + s • J)) *
      double J)) = fun s : ℝ => 2 * (trace (NormedSpace.exp (M + s • J)) *
        trace (NormedSpace.exp (M + s • J) * J)) := by
    funext s
    change trace (tensor _ _ * (tensor J 1 + tensor 1 J)) = _
    rw [mul_add, trace_add, tensor_mul, tensor_mul, trace_tensor, trace_tensor, mul_one]
    ring
  rw [he] at h
  have h' := ((hasDerivAt_Z M J).mul (hasDerivAt_trace_line M J J)).const_mul 2
  have h'' := h.unique h'
  simp only [zero_smul, add_zero, trace_kernel_zero hM hJ, zero_mul, zero_add] at h''
  rw [h'']
  unfold pair
  ring

end

theorem trace_double (M T : Challenge.Op X) :
    trace (NormedSpace.exp (double M) * double T) =
      2 * trace (NormedSpace.exp M) * trace (NormedSpace.exp M * T) := by
  rw [double_exp]
  change trace (tensor _ _ * (tensor T 1 + tensor 1 T)) = _
  rw [mul_add, trace_add, tensor_mul, tensor_mul, trace_tensor, trace_tensor, mul_one]
  ring

/-! ### Values in terms of the symmetrized correlations -/

section Values

variable {w : X → X → ℝ} (v : X → ℝ) {β : ℝ}

theorem symm_sum (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (z u : X) :
    F (gen w v β) z u + Fr (gen w v β) z u = ((2 * Z w v β * symmCorr w v β z u : ℝ) : ℂ) := by
  rw [Fr_eq]
  unfold symmCorr
  by_cases h : z = u
  · subst u
    rw [if_pos rfl, if_pos rfl, (trace_exp_eq v hb hw).1]
    push_cast
    ring
  · rw [if_neg h, if_neg h, F_eq_corr v hb hw]
    push_cast
    ring

theorem symmCorr_symm (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (x y : X) : symmCorr w v β x y = symmCorr w v β y x := by
  unfold symmCorr
  by_cases h : x = y
  · subst y
    rfl
  · rw [if_neg h, if_neg (Ne.symm h), corr_symm v hb hw hs]

theorem symmCorr_pos (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) (x y : X) :
    0 < symmCorr w v β x y := by
  unfold symmCorr
  split_ifs
  · norm_num
  · exact corr_pos v hb hw hd hc x y

/-- The endpoint identity for the expectation of the mixed term. -/
theorem value_exchange (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    {x y : X} (hxy : x ≠ y) (u : X) :
    trace (tensor (NormedSpace.exp (gen w v β)) (NormedSpace.exp (gen w v β)) *
      ((1 / 2 : ℂ) • antiComm (exchange u) (cross x y))) =
      ((2 * Z w v β ^ 2 * (symmCorr w v β x u * symmCorr w v β y u) : ℝ) : ℂ) := by
  rw [pair_trace (charge_gen w v β), Fr_eq, Fr_eq, symmCorr_symm v hb hw hs y u]
  unfold symmCorr
  by_cases h₁ : x = u
  · subst u
    rw [if_pos rfl, if_neg hxy, if_pos rfl, if_neg hxy, (trace_exp_eq v hb hw).1,
      F_eq_corr v hb hw, F_eq_corr v hb hw]
    push_cast
    ring
  · by_cases h₂ : u = y
    · subst u
      rw [if_neg h₁, if_pos rfl, if_neg h₁, if_pos rfl, (trace_exp_eq v hb hw).1,
        F_eq_corr v hb hw, F_eq_corr v hb hw]
      push_cast
      ring
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂, F_eq_corr v hb hw, F_eq_corr v hb hw]
      push_cast
      ring

end Values

end Bec.Pairing

#print axioms Bec.Pairing.pair_exchange
#print axioms Bec.Pairing.pair_current
#print axioms Bec.Pairing.value_exchange
#print axioms Bec.Pairing.pair_self_nonpos
