import GibbsPath
import Kernel
import Cone
import Pairing

/-! Abstract second variation and norm bounds for exponentials of finite generators. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Topology
open Matrix

namespace Bec.SecondVar

open Cone Kernel TraceDerivatives GibbsPath Pairing

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Entrywise product with a real function. -/
def mulE (A : Matrix n n ℂ) (θ : n → n → ℝ) : Matrix n n ℂ := fun p q => A p q * (θ p q : ℂ)

/-- Any real phase assignment that vanishes on the diagonal gives a nonnegative second variation. -/
theorem second_variation_nonneg {A : Matrix n n ℂ} (hA : Metzler A) (θ : n → n → ℝ)
    (hθ : ∀ p, θ p p = 0) :
    0 ≤ (trace (NormedSpace.exp A * mulE A fun p q => θ p q ^ 2)).re +
      (pair A (mulE A θ) (mulE A θ)).re := by
  let K : Unit → Matrix n n ℂ := fun _ => A
  let a : Unit → n → n → ℝ := fun _ => θ
  have h₀ (s : ℝ) : phaseJet K a 0 s = fun p q => A p q * phase (θ p q) s := by
    ext p q
    simp [phaseJet, K, a]
  have hz : phaseJet K a 0 0 = A := by
    ext p q
    simp [h₀, phase]
  have h₁ : phaseJet K a 1 0 = Complex.I • mulE A θ := by
    ext p q
    simp [phaseJet, K, a, phase, mulE]
    ring
  have h₂ : phaseJet K a 2 0 = -mulE A fun p q => θ p q ^ 2 := by
    ext p q
    simp [phaseJet, K, a, phase, mulE, mul_pow]
  have hmax : ∀ s, realTrace (NormedSpace.exp ((0 : Matrix n n ℂ) + phaseJet K a 0 s)) ≤
      realTrace (NormedSpace.exp ((0 : Matrix n n ℂ) + phaseJet K a 0 0)) := by
    intro s
    let P : Matrix n n ℝ := fun p q => (A p q).re
    have hP (p q : n) : A p q = (P p q : ℂ) := by
      by_cases h : p = q
      · subst q
        exact Complex.ext rfl (by simpa using hA.1 p)
      · exact Complex.ext rfl (by simpa using (Complex.le_def.mp (hA.2 p q h)).2.symm)
    have hreal : trace (NormedSpace.exp A) = ((trace (NormedSpace.exp P) : ℝ) : ℂ) := by
      let f : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
      have hf : Continuous f := by
        apply continuous_matrix
        intro p q
        exact Complex.continuous_ofReal.comp (continuous_apply_apply p q)
      have hm : A = f P := by
        ext p q
        exact hP p q
      have h := NormedSpace.map_exp f hf P
      rw [hm]
      refine (congrArg Matrix.trace h).symm.trans ?_
      simp [Matrix.trace, f, RingHom.mapMatrix_apply]
      rfl
    rw [hz, zero_add, zero_add, realTrace_apply, realTrace_apply, hreal, Complex.ofReal_re]
    refine re_trace_exp_le_realDiag _ P (fun p => ?_) fun p q hpq => ?_
    · rw [h₀]
      simp [hθ, phase, hP p p]
    · rw [h₀]
      have hn : 0 ≤ P p q := (Complex.le_def.mp (hA.2 p q hpq)).1
      simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hP p q, Complex.norm_real, Real.norm_of_nonneg hn]
  have h := second_deriv_nonpos hmax
    (fun s => (hasDerivAt_phasePath_trace 0 K a s).differentiableAt)
    (hasDerivAt_deriv_phasePath_trace 0 K a 0)
  simp only [zero_add, hz, h₁, h₂, map_add] at h
  have e : realTrace (kernel A A (Complex.I • mulE A θ) * (Complex.I • mulE A θ)) =
      -(pair A (mulE A θ) (mulE A θ)).re := by
    change (pair A (Complex.I • mulE A θ) (Complex.I • mulE A θ)).re = _
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, Complex.I_mul_I]
    simp
  rw [e, realTrace_apply, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  linarith

/-! ### Norm bounds by row sums -/

private theorem norm_exp_le [Nonempty n] (A : Matrix n n ℂ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hs : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A ^ k : Matrix n n ℂ) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hr : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ‖A‖ ^ k) (Real.exp ‖A‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖
  rw [show NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • A ^ k : Matrix n n ℂ) from
    congrFun (NormedSpace.exp_eq_tsum ℂ) A]
  refine tsum_of_norm_bounded hr fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le A k) (by positivity)

/-- A diagonal bound plus the row sums of the hopping part control the exponential. -/
theorem norm_exp_le_of_rows {A : Matrix n n ℂ} {r : ℝ} (hd : ∀ p, (A p p).im = 0)
    (hr : ∀ p, (A p p).re + ∑ q ∈ Finset.univ.erase p, ‖A p q‖ ≤ r) :
    ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  rcases isEmpty_or_nonempty n with he | he
  · have : NormedSpace.exp A = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact (Real.exp_pos r).le
  let c : ℝ := ∑ k, |(A k k).re|
  have hc (p : n) : 0 ≤ (A p p).re + c := by
    have h : |(A p p).re| ≤ c := Finset.single_le_sum (f := fun k => |(A k k).re|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ p)
    linarith [neg_abs_le (A p p).re]
  have hdiag (p : n) : A p p + (c : ℂ) = (((A p p).re + c : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hd p])
  have hrow : ‖A + (c : ℂ) • (1 : Matrix n n ℂ)‖ ≤ r + c := by
    have hrc : 0 ≤ r + c := by
      obtain ⟨p⟩ := he
      have h₁ := hr p
      have h₂ := hc p
      have h₃ : 0 ≤ ∑ q ∈ Finset.univ.erase p, ‖A p q‖ := Finset.sum_nonneg fun q _ => norm_nonneg _
      linarith
    rw [Matrix.linfty_opNorm_def]
    rw [← Real.coe_toNNReal _ hrc, NNReal.coe_le_coe]
    refine Finset.sup_le fun p _ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hrc]
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have h₁ : ‖(A + (c : ℂ) • (1 : Matrix n n ℂ)) p p‖ = (A p p).re + c := by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hdiag,
        Complex.norm_real, Real.norm_of_nonneg (hc p)]
    have h₂ : ∑ q ∈ Finset.univ.erase p, ‖(A + (c : ℂ) • (1 : Matrix n n ℂ)) p q‖ =
        ∑ q ∈ Finset.univ.erase p, ‖A p q‖ := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hq).symm,
        smul_zero, add_zero]
    rw [h₁, h₂]
    linarith [hr p]
  rw [exp_of_shift A c, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-c) * ‖NormedSpace.exp (A + (c : ℂ) • (1 : Matrix n n ℂ))‖
      ≤ Real.exp (-c) * Real.exp (r + c) :=
        mul_le_mul_of_nonneg_left ((norm_exp_le _).trans (Real.exp_le_exp.mpr hrow)) (Real.exp_pos _).le
    _ = Real.exp r := by rw [← Real.exp_add]; congr 1; ring

/-- The trace is at most the dimension times the row-sum norm. -/
theorem norm_trace_le (T : Matrix n n ℂ) : ‖trace T‖ ≤ Fintype.card n * ‖T‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ p ∈ Finset.univ, ‖T.diag p‖ ≤ ‖T‖ := fun p _ => by
    rw [Matrix.linfty_opNorm_def]
    have h₁ : ‖T p p‖₊ ≤ ∑ q, ‖T p q‖₊ :=
      Finset.single_le_sum (f := fun q => ‖T p q‖₊) (fun _ _ => by positivity) (Finset.mem_univ p)
    exact_mod_cast h₁.trans (Finset.le_sup (f := fun p => ∑ q, ‖T p q‖₊) (Finset.mem_univ p))
  simpa using Finset.sum_le_card_nsmul _ _ _ h

/-- The pairing is controlled by the same exponential bound. -/
theorem norm_pair_le {A Y W : Matrix n n ℂ} {r : ℝ} (hd : ∀ p, (A p p).im = 0)
    (hr : ∀ p, (A p p).re + ∑ q ∈ Finset.univ.erase p, ‖A p q‖ ≤ r) :
    ‖pair A Y W‖ ≤ Fintype.card n * (Real.exp r * ‖Y‖ * ‖W‖) := by
  have hscale {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * r) := by
    refine norm_exp_le_of_rows (fun p => by simp [hd p]) fun p => ?_
    have h : ((t • A) p p).re + ∑ q ∈ Finset.univ.erase p, ‖(t • A) p q‖ =
        t * ((A p p).re + ∑ q ∈ Finset.univ.erase p, ‖A p q‖) := by
      simp only [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg ht, ← Finset.mul_sum, mul_add]
      simp
    rw [h]
    exact mul_le_mul_of_nonneg_left (hr p) ht
  unfold pair
  rw [trace_kernel]
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖trace (NormedSpace.exp (t • A) * Y *
      NormedSpace.exp ((1 - t) • A) * W)‖ ≤ Fintype.card n * (Real.exp r * ‖Y‖ * ‖W‖) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖Y‖ * ‖NormedSpace.exp ((1 - t) • A)‖ * ‖W‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ Real.exp (t * r) * ‖Y‖ * Real.exp ((1 - t) * r) * ‖W‖ := by
          have h₁ := hscale ht.1.le
          have h₂ := hscale (sub_nonneg.mpr ht.2)
          gcongr
      _ = Real.exp r * ‖Y‖ * ‖W‖ := by
          have : Real.exp r = Real.exp (t * r) * Real.exp ((1 - t) * r) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [this]
          ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

end Bec.SecondVar

#print axioms Bec.SecondVar.second_variation_nonneg
#print axioms Bec.SecondVar.norm_pair_le
