import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open scoped Matrix.Norms.Operator Topology Interval
open Filter NormedSpace

namespace Bec.TraceDerivatives

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The exponential difference kernel, with independent left and right generators. -/
def kernel (X Y B : R) : R := ∫ t : ℝ in (0 : ℝ)..1, exp (t • X) * B * exp ((1 - t) • Y)

private theorem continuous_exp_real : Continuous (exp : R → R) :=
  continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

theorem exp_sub (X Y : R) : exp X - exp Y = kernel X Y (X - Y) := by
  unfold kernel
  symm
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t • X) * exp ((1 - t) • Y))
      (exp (t • X) * (X - Y) * exp ((1 - t) • Y)) t := by
    have hX := hasDerivAt_exp_smul_const X t
    have ht : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hY := (hasDerivAt_exp_smul_const' Y (1 - t)).scomp t ht
    convert hX.mul hY using 1
    · rfl
    · change exp (t • X) * (X - Y) * exp ((1 - t) • Y) =
        (exp (t • X) * X) * exp ((1 - t) • Y) + exp (t • X) * (-1 : ℝ) •
          (Y * exp ((1 - t) • Y))
      simp only [neg_smul, one_smul, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, mul_assoc]
  have hi : IntervalIntegrable
      (fun t : ℝ => exp (t • X) * (X - Y) * exp ((1 - t) • Y))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (continuous_exp_real.comp (continuous_id.smul continuous_const)).mul
      continuous_const |>.mul
      (continuous_exp_real.comp ((continuous_const.sub continuous_id).smul continuous_const))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) hi

omit [CompleteSpace R] in
theorem kernel_smul (X Y B : R) (c : ℝ) : kernel X Y (c • B) = c • kernel X Y B := by
  simp only [kernel, mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul]

theorem continuous_kernel : Continuous (fun p : R × R × R => kernel p.1 p.2.1 p.2.2) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((continuous_exp_real.comp (continuous_snd.smul continuous_fst.fst)).mul
    continuous_fst.snd.snd).mul
    (continuous_exp_real.comp
      ((continuous_const.sub continuous_snd).smul continuous_fst.snd.fst))

theorem hasDerivAt_exp_path {A : ℝ → R} {B : R} {x : ℝ} (hA : HasDerivAt A B x) :
    HasDerivAt (fun s => exp (A s)) (kernel (A x) (A x) B) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h : Tendsto (fun y => kernel (A y) (A x) (slope A x y)) (𝓝[≠] x)
      (𝓝 (kernel (A x) (A x) B)) :=
    (continuous_kernel.continuousAt (x := (A x, A x, B))).tendsto.comp
      ((hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds hA.tendsto_slope))
  convert h using 1
  ext y
  simp only [slope_def_module, exp_sub (A y) (A x), kernel_smul]

theorem kernel_zero_zero (B : R) : kernel 0 0 B = B := by
  simp [kernel, intervalIntegral.integral_const]

end Algebra

/-- The two-eigenvalue scalar coefficient, including its value at a collision. -/
theorem scalar_kernel (x y : ℝ) :
    kernel x y (1 : ℝ) = if x = y then exp x else (exp x - exp y) / (x - y) := by
  split_ifs with h
  · subst y
    have hi (t : ℝ) : exp (t • x) * (1 : ℝ) * exp ((1 - t) • x) = exp x := by
      rw [mul_one, ← exp_add_of_commute (Commute.all _ _), ← add_smul, add_sub_cancel, one_smul]
    simp only [kernel, hi, intervalIntegral.integral_const, sub_zero, one_smul]
  · have he := exp_sub x y
    have hs := kernel_smul x y (1 : ℝ) (x - y)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at hs
    rw [hs] at he
    apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
    rw [mul_comm]
    exact he.symm

section Matrix

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

/-- The real part of the matrix trace, as a continuous real-linear map. -/
def realTrace : Mat n →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap

omit [DecidableEq n] in
@[simp] theorem realTrace_apply (Q : Mat n) : realTrace Q = (Matrix.trace Q).re := rfl

theorem realTrace_kernel (Q B : Mat n) : realTrace (kernel Q Q B) = realTrace (exp Q * B) := by
  have hc : Continuous (fun t : ℝ => exp (t • Q) * B * exp ((1 - t) • Q)) := by
    fun_prop
  have h (t : ℝ) : realTrace (exp (t • Q) * B * exp ((1 - t) • Q)) =
      realTrace (exp Q * B) := by
    have hc' : Commute ((1 - t) • Q) (t • Q) :=
      ((Commute.refl Q).smul_left (1 - t)).smul_right t
    have he : exp ((1 - t) • Q) * exp (t • Q) = exp Q := calc
      _ = exp (((1 - t) • Q) + t • Q) := (exp_add_of_commute hc').symm
      _ = exp Q := by rw [← add_smul, sub_add_cancel, one_smul]
    simp only [realTrace_apply]
    rw [Matrix.trace_mul_comm, ← mul_assoc, he]
  calc
    realTrace (kernel Q Q B) = ∫ t : ℝ in (0 : ℝ)..1,
        realTrace (exp (t • Q) * B * exp ((1 - t) • Q)) :=
      (realTrace.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)).symm
    _ = realTrace (exp Q * B) := by
      simp only [h, intervalIntegral.integral_const, sub_zero, one_smul]

theorem hasDerivAt_realTrace_exp {A : ℝ → Mat n} {B : Mat n} {x : ℝ}
    (hA : HasDerivAt A B x) :
    HasDerivAt (fun s => realTrace (exp (A s))) (realTrace (exp (A x) * B)) x := by
  rw [← realTrace_kernel]
  exact realTrace.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_exp_path hA)

theorem hasDerivAt_deriv_realTrace_exp {A B : ℝ → Mat n} {C : Mat n} {x : ℝ}
    (hA : ∀ s, HasDerivAt A (B s) s) (hB : HasDerivAt B C x) :
    HasDerivAt (deriv (fun s => realTrace (exp (A s))))
      (realTrace (exp (A x) * C + kernel (A x) (A x) (B x) * B x)) x := by
  have he : (deriv (fun s => realTrace (exp (A s)))) =
      fun s => realTrace (exp (A s) * B s) :=
    funext fun s => (hasDerivAt_realTrace_exp (hA s)).deriv
  rw [he]
  rw [add_comm]
  exact realTrace.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_exp_path (hA x)).mul hB)

end Matrix

end Bec.TraceDerivatives

#print axioms Bec.TraceDerivatives.exp_sub
#print axioms Bec.TraceDerivatives.hasDerivAt_exp_path
#print axioms Bec.TraceDerivatives.scalar_kernel
#print axioms Bec.TraceDerivatives.hasDerivAt_realTrace_exp
#print axioms Bec.TraceDerivatives.hasDerivAt_deriv_realTrace_exp
