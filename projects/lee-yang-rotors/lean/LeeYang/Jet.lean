import Mathlib

/-! First and second derivatives of multivariate polynomials along vectors and curves. -/

open MvPolynomial Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeeYang

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- First derivative of `g` at `v` in the direction `x`. -/
noncomputable def D1 (g : MvPolynomial σ ℂ) (v x : σ → ℂ) : ℂ :=
  ∑ i, x i * eval v (pderiv i g)

/-- Second derivative of `g` at `v` in the directions `x`, `y`. -/
noncomputable def D2 (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) : ℂ :=
  ∑ i, ∑ j, x i * y j * eval v (pderiv i (pderiv j g))

theorem pderiv_comm (i j : σ) (g : MvPolynomial σ ℂ) :
    pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
  classical
  have : ⁅(pderiv i : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)),
      (pderiv j : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    simp only [Derivation.commutator_apply, pderiv_X, Derivation.coe_zero, Pi.zero_apply]
    by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [Pi.single_apply, h1, h2]
  have h := congrArg (fun D => D g) this
  simpa [Derivation.commutator_apply, sub_eq_zero] using h

theorem D2_symm (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) : D2 g v x y = D2 g v y x := by
  unfold D2
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pderiv_comm]; ring

theorem D1_add (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) :
    D1 g v (x + y) = D1 g v x + D1 g v y := by
  simp [D1, add_mul, sum_add_distrib]

theorem D1_smul (g : MvPolynomial σ ℂ) (v x : σ → ℂ) (c : ℂ) :
    D1 g v (c • x) = c * D1 g v x := by
  simp [D1, mul_sum, mul_assoc]

theorem D2_add_left (g : MvPolynomial σ ℂ) (v x y z : σ → ℂ) :
    D2 g v (x + y) z = D2 g v x z + D2 g v y z := by
  simp [D2, add_mul, sum_add_distrib]

theorem D2_smul_left (g : MvPolynomial σ ℂ) (v x z : σ → ℂ) (c : ℂ) :
    D2 g v (c • x) z = c * D2 g v x z := by
  simp [D2, mul_sum, mul_assoc]

theorem D2_add_right (g : MvPolynomial σ ℂ) (v x y z : σ → ℂ) :
    D2 g v z (x + y) = D2 g v z x + D2 g v z y := by
  rw [D2_symm, D2_add_left, D2_symm g v x, D2_symm g v y]

theorem D2_smul_right (g : MvPolynomial σ ℂ) (v x z : σ → ℂ) (c : ℂ) :
    D2 g v z (c • x) = c * D2 g v z x := by
  rw [D2_symm, D2_smul_left, D2_symm]

theorem D1_single [DecidableEq σ] (g : MvPolynomial σ ℂ) (v : σ → ℂ) (i : σ) :
    D1 g v (Pi.single i 1) = eval v (pderiv i g) := by
  simp [D1, Pi.single_apply]

theorem D2_single [DecidableEq σ] (g : MvPolynomial σ ℂ) (v : σ → ℂ) (i j : σ) :
    D2 g v (Pi.single i 1) (Pi.single j 1) = eval v (pderiv i (pderiv j g)) := by
  simp [D2, Pi.single_apply]

/-- Chain rule for a substitution of one-variable polynomials. -/
theorem derivative_aeval (g : MvPolynomial σ ℂ) (f : σ → Polynomial ℂ) :
    Polynomial.derivative (aeval f g) =
      ∑ i, aeval f (pderiv i g) * Polynomial.derivative (f i) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p k hp =>
    have h1 : ∀ i, aeval f (pderiv i (p * X k)) * Polynomial.derivative (f i) =
        (if i = k then aeval f p * Polynomial.derivative (f k) else 0) +
          aeval f (pderiv i p) * Polynomial.derivative (f i) * f k := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases h : i = k
      · subst h; simp; ring
      · rw [Pi.single_apply, if_neg (Ne.symm h), if_neg h]; simp; ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, map_mul, aeval_X,
      Polynomial.derivative_mul, hp, sum_mul, add_comm]
    simp

/-- Chain rule for a substitution of multivariate polynomials. -/
theorem pderiv_aeval_mv (g : MvPolynomial σ ℂ) (f : σ → MvPolynomial τ ℂ) (k : τ) :
    pderiv k (aeval f g) = ∑ i, aeval f (pderiv i g) * pderiv k (f i) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p j hp =>
    have h1 : ∀ i, aeval f (pderiv i (p * X j)) * pderiv k (f i) =
        (if i = j then aeval f p * pderiv k (f j) else 0) +
          aeval f (pderiv i p) * pderiv k (f i) * f j := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases h : i = j
      · subst h; rw [Pi.single_eq_same, map_one, if_pos rfl]; ring
      · rw [Pi.single_apply, if_neg (Ne.symm h), if_neg h, map_zero]; ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, map_mul, aeval_X,
      Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, ← sum_mul]
    simp [mul_comm]

omit [Fintype σ] [Fintype τ] in
theorem eval_aeval_mv (g : MvPolynomial σ ℂ) (f : σ → MvPolynomial τ ℂ) (v : τ → ℂ) :
    eval v (aeval f g) = eval (fun i => eval v (f i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

/-- The curve `ε ↦ g (v + ε x + ε² y)` as a polynomial in `ε`. -/
noncomputable def curve (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (v i) + Polynomial.C (x i) * Polynomial.X
    + Polynomial.C (y i) * Polynomial.X ^ 2) g

omit [Fintype σ] in
theorem eval_aeval_poly (g : MvPolynomial σ ℂ) (f : σ → Polynomial ℂ) (t : ℂ) :
    (aeval f g).eval t = eval (fun i => (f i).eval t) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem curve_eval (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) (t : ℂ) :
    (curve g v x y).eval t = eval (v + t • x + t ^ 2 • y) g := by
  rw [curve, eval_aeval_poly]
  congr 1
  congr 1
  funext i; simp; ring

theorem coord_deriv (a b c t : ℂ) : (Polynomial.derivative (Polynomial.C a + Polynomial.C b *
    Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)).eval t = b + 2 * c * t := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_zero]
  push_cast; ring

theorem coord_deriv2 (a b c t : ℂ) : (Polynomial.derivative (Polynomial.derivative
    (Polynomial.C a + Polynomial.C b *
    Polynomial.X + Polynomial.C c * Polynomial.X ^ 2))).eval t = 2 * c := by
  have : Polynomial.derivative (Polynomial.C a + Polynomial.C b *
      Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) =
      Polynomial.C b + Polynomial.C (2 * c) * Polynomial.X := by
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C_mul_X_pow]
    simp [mul_comm]
  rw [this, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul_X]
  simp

theorem coord_eval_zero (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) :
    (aeval (fun i => Polynomial.C (v i) + Polynomial.C (x i) *
      Polynomial.X + Polynomial.C (y i) * Polynomial.X ^ 2) g).eval 0 = eval v g :=
  (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact (curve_eval g v x y 0).trans (by simp))

theorem curve_coeff_zero (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) :
    (curve g v x y).coeff 0 = eval v g := by
  rw [Polynomial.coeff_zero_eq_eval_zero, curve_eval]; simp

theorem curve_coeff_one (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) :
    (curve g v x y).coeff 1 = D1 g v x := by
  have h : (curve g v x y).coeff 1 = (Polynomial.derivative (curve g v x y)).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  rw [h, curve, derivative_aeval, Polynomial.eval_finsetSum, D1]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, coord_eval_zero, coord_deriv]
  ring

theorem curve_coeff_two (g : MvPolynomial σ ℂ) (v x y : σ → ℂ) :
    (curve g v x y).coeff 2 = D1 g v y + D2 g v x x / 2 := by
  have h : (curve g v x y).coeff 2 =
      (Polynomial.derivative (Polynomial.derivative (curve g v x y))).eval 0 / 2 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]; norm_num
  have e := fun q => coord_eval_zero q v x y
  rw [h, curve, derivative_aeval, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  have : ∀ i, (Polynomial.derivative (aeval (fun i => Polynomial.C (v i) + Polynomial.C (x i) *
      Polynomial.X + Polynomial.C (y i) * Polynomial.X ^ 2) (pderiv i g) *
      Polynomial.derivative (Polynomial.C (v i) + Polynomial.C (x i) *
      Polynomial.X + Polynomial.C (y i) * Polynomial.X ^ 2))).eval 0
      = (∑ j, x j * eval v (pderiv j (pderiv i g))) * x i + eval v (pderiv i g) * (2 * y i) := by
    intro i
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      derivative_aeval, Polynomial.eval_finsetSum, e, coord_deriv, coord_deriv2]
    have : ∀ j, (aeval (fun i => Polynomial.C (v i) + Polynomial.C (x i) *
      Polynomial.X + Polynomial.C (y i) * Polynomial.X ^ 2) (pderiv j (pderiv i g)) *
      Polynomial.derivative (Polynomial.C (v j) + Polynomial.C (x j) *
      Polynomial.X + Polynomial.C (y j) * Polynomial.X ^ 2)).eval 0
      = x j * eval v (pderiv j (pderiv i g)) := by
      intro j; rw [Polynomial.eval_mul, e, coord_deriv]; ring
    rw [sum_congr rfl fun j _ => this j]; ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, add_div, add_comm]
  congr 1
  · rw [D1, sum_div]; refine sum_congr rfl fun i _ => by ring
  · rw [D2_symm, D2]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
    rw [pderiv_comm]; ring

/-- The restriction of `g` to the complex line `v + t w`. -/
noncomputable def line (g : MvPolynomial σ ℂ) (v w : σ → ℂ) : Polynomial ℂ := curve g v w 0

theorem line_eval (g : MvPolynomial σ ℂ) (v w : σ → ℂ) (t : ℂ) :
    (line g v w).eval t = eval (v + t • w) g := by
  rw [line, curve_eval]; simp

theorem line_natDegree (g : MvPolynomial σ ℂ) (v w : σ → ℂ) :
    (line g v w).natDegree ≤ g.totalDegree := by
  rw [line, curve]
  refine (MvPolynomial.aeval_natDegree_le (m := g.totalDegree) (n := 1) g le_rfl _
    (fun i => ?_)).trans (by simp)
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  compute_degree

end LeeYang
