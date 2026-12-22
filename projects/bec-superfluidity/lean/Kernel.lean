import TraceDerivatives
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The derivative kernel under traces: symmetry, positivity and change of algebra. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology Interval ComplexOrder
open Filter Matrix NormedSpace

namespace Bec.Kernel

open TraceDerivatives

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The trace against a fixed matrix, as a continuous real-linear map. -/
def trMul (W : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap n ℝ ℂ).comp (LinearMap.mulRight ℝ W))

@[simp] theorem trMul_apply (W T : Matrix n n ℂ) : trMul W T = trace (T * W) := rfl

theorem hasDerivAt_line (M J : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => exp (M + s • J)) (kernel M M J) 0 := by
  have h : HasDerivAt (fun s : ℝ => M + s • J) J 0 := by
    have h₀ := ((hasDerivAt_id (0 : ℝ)).smul_const J).const_add M
    rw [one_smul] at h₀
    exact h₀
  have h₁ := hasDerivAt_exp_path h
  have h₂ : M + (0 : ℝ) • J = M := by rw [zero_smul, add_zero]
  rw [h₂] at h₁
  exact h₁

theorem hasDerivAt_trace_line (M J W : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => trace (exp (M + s • J) * W)) (trace (kernel M M J * W)) 0 :=
  (trMul W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line M J)

/-- A continuous algebra map commutes with the kernel. -/
theorem map_kernel (φ : Matrix n n ℂ →ₐ[ℝ] Matrix m m ℂ) (A Y : Matrix n n ℂ) :
    φ (kernel A A Y) = kernel (φ A) (φ A) (φ Y) := by
  have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have h₁ := (LinearMap.toContinuousLinearMap φ.toLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_line A Y)
  have h₂ := hasDerivAt_line (φ A) (φ Y)
  refine HasDerivAt.unique h₁ ?_
  have he : (⇑(LinearMap.toContinuousLinearMap φ.toLinearMap) ∘ fun s : ℝ => exp (A + s • Y)) =
      fun s : ℝ => exp (φ A + s • φ Y) := by
    funext s
    change φ (exp (A + s • Y)) = _
    have h := map_exp (φ : Matrix n n ℂ →+* Matrix m m ℂ) hφ (A + s • Y)
    have h' : φ (A + s • Y) = φ A + s • φ Y := by rw [map_add, map_smul]
    exact h.trans (congrArg exp h')
  rw [he]
  exact h₂

theorem trace_kernel (A Y W : Matrix n n ℂ) :
    trace (kernel A A Y * W) =
      ∫ t : ℝ in (0 : ℝ)..1, trace (exp (t • A) * Y * exp ((1 - t) • A) * W) := by
  have hc : Continuous (fun t : ℝ => exp (t • A) * Y * exp ((1 - t) • A)) := by fun_prop
  exact ((trMul W).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)).symm

theorem trace_kernel_symm (A Y W : Matrix n n ℂ) :
    trace (kernel A A Y * W) = trace (kernel A A W * Y) := by
  rw [trace_kernel, trace_kernel]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => trace (exp (t • A) * Y * exp ((1 - t) • A) * W)) 1
  simp only [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [sub_sub_cancel]
  generalize exp (t • A) = P
  generalize exp ((1 - t) • A) = Q
  calc trace (Q * Y * P * W) = trace ((Q * Y) * (P * W)) := by rw [mul_assoc (Q * Y)]
    _ = trace ((P * W) * (Q * Y)) := Matrix.trace_mul_comm _ _
    _ = trace (P * W * Q * Y) := by rw [← mul_assoc]

theorem trace_kernel_nonneg {A Y : Matrix n n ℂ} (hA : A.IsHermitian) (hY : Y.IsHermitian) :
    0 ≤ (trace (kernel A A Y * Y)).re := by
  have hc : Continuous (fun t : ℝ => exp (t • A) * Y * exp ((1 - t) • A) * Y) := by fun_prop
  have h : (trace (kernel A A Y * Y)).re =
      ∫ t : ℝ in (0 : ℝ)..1, (trace (exp (t • A) * Y * exp ((1 - t) • A) * Y)).re := by
    rw [trace_kernel]
    exact (Complex.reCLM.intervalIntegral_comp_comm
      ((((Matrix.traceLinearMap n ℝ ℂ).continuous_of_finiteDimensional).comp hc).intervalIntegrable
        (μ := MeasureTheory.volume) 0 1)).symm
  rw [h]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
  have half (r : ℝ) : exp (r • A) = exp ((r / 2) • A) * exp ((r / 2) • A) := by
    have h₁ := exp_add_of_commute (Commute.refl ((r / 2) • A))
    rw [← add_smul, add_halves] at h₁
    exact h₁
  have herm (r : ℝ) : (exp (r • A))ᴴ = exp (r • A) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq, star_trivial]
  let P := exp ((t / 2) • A)
  let Q := exp (((1 - t) / 2) • A)
  have hp : trace (exp (t • A) * Y * exp ((1 - t) • A) * Y) = trace ((P * Y * Q) * (P * Y * Q)ᴴ) := by
    rw [half t, half (1 - t)]
    change trace (P * P * Y * (Q * Q) * Y) = _
    simp only [Matrix.conjTranspose_mul, hY.eq]
    rw [show Pᴴ = P from herm _, show Qᴴ = Q from herm _]
    rw [show P * P * Y * (Q * Q) * Y = P * (P * Y * Q * (Q * Y)) by simp only [mul_assoc],
      Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [hp]
  exact (Complex.le_def.mp (Matrix.posSemidef_self_mul_conjTranspose (P * Y * Q)).trace_nonneg).1

/-- At a global maximum the second derivative is not positive. -/
theorem second_deriv_nonpos {g : ℝ → ℝ} {c : ℝ} (hmax : ∀ s, g s ≤ g 0)
    (hd : Differentiable ℝ g) (h : HasDerivAt (deriv g) c 0) : c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  have h₀ : deriv g 0 = 0 := by
    have : IsLocalMax g 0 := Filter.Eventually.of_forall hmax
    exact this.deriv_eq_zero
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [h.deriv]; exact hc) h₀ hd.continuous.continuousAt
  have he : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin] with s hs using le_antisymm (hmax s) hs
  have he' : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
    have := he.deriv
    simpa using this
  have := (h.congr_of_eventuallyEq he'.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  linarith

end Bec.Kernel

#print axioms Bec.Kernel.trace_kernel_symm
#print axioms Bec.Kernel.trace_kernel_nonneg
#print axioms Bec.Kernel.map_kernel
#print axioms Bec.Kernel.second_deriv_nonpos
