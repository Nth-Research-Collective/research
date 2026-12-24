import LeeYang.Challenge
import LeeYang.Jet

/-! Analytic derivatives of polynomial functions, in terms of formal derivatives. -/

open MvPolynomial Finset

namespace LeeYang

theorem differentiable_eval {n : ℕ} (g : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun q : Fin n → ℂ => eval q g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p k hp => simp only [map_mul, eval_X]; exact hp.fun_mul (differentiable_apply k)

variable {σ : Type*} [Fintype σ]

theorem deriv_line (g : MvPolynomial σ ℂ) (v w : σ → ℂ) :
    deriv (fun t : ℂ => eval (v + t • w) g) 0 = D1 g v w := by
  simp only [← line_eval]
  rw [Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, line, curve_coeff_one]
  simp

theorem deriv2_line (g : MvPolynomial σ ℂ) (v w : σ → ℂ) :
    iteratedDeriv 2 (fun t : ℂ => eval (v + t • w) g) 0 = D2 g v w w := by
  simp only [← line_eval]
  have h : deriv (fun t : ℂ => (line g v w).eval t) = fun t => (line g v w).derivative.eval t :=
    funext fun t => Polynomial.deriv _
  rw [iteratedDeriv_succ, iteratedDeriv_one, h, Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative, Polynomial.coeff_derivative, line, curve_coeff_two]
  simp only [D1, Pi.zero_apply, zero_mul, sum_const_zero]; push_cast; ring

theorem grad_eval {n : ℕ} (g : MvPolynomial (Fin n) ℂ) (q : Fin n → ℂ) :
    Challenge.grad (fun q => eval q g) q = fun i => eval q (pderiv i g) := by
  classical
  funext i
  rw [Challenge.grad, ← (differentiable_eval g q).lineDeriv_eq_fderiv, lineDeriv, deriv_line, D1_single]

end LeeYang
