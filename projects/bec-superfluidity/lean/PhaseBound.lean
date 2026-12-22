import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Entrywise comparison for powers of finite matrices. -/

open scoped BigOperators Matrix.Norms.Operator

namespace Bec

theorem norm_pow_entry_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (P : Matrix ι ι ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ P i j) (n : ℕ) (i j : ι) :
    ‖(M ^ n) i j‖ ≤ (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.one_apply_ne hij]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    calc
      ‖∑ k, (M ^ n) i k * M k j‖ ≤ ∑ k, ‖(M ^ n) i k * M k j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k, (P ^ n) i k * P k j := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        exact mul_le_mul (ih i k) (h k j) (norm_nonneg _) ((norm_nonneg _).trans (ih i k))

#print axioms norm_pow_entry_le

private theorem exp_hasSum {𝕂 ι : Type} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕂) (i j : ι) :
    HasSum (fun n : ℕ => (n.factorial⁻¹ : 𝕂) * (M ^ n) i j) ((NormedSpace.exp M) i j) := by
  rw [NormedSpace.exp_eq_tsum 𝕂]
  let e : Matrix ι ι 𝕂 →+ 𝕂 := ⟨⟨fun A => A i j, rfl⟩, fun _ _ => rfl⟩
  exact (NormedSpace.expSeries_summable' (𝕂 := 𝕂) M).hasSum.map e (continuous_apply_apply i j)

theorem norm_exp_entry_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (P : Matrix ι ι ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ P i j) (i j : ι) :
    ‖(NormedSpace.exp M) i j‖ ≤ (NormedSpace.exp P) i j := by
  refine le_of_tendsto_of_tendsto' (exp_hasSum M i j).norm (exp_hasSum P i j) fun s => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_entry_le M P h n i j) (by positivity)

#print axioms norm_exp_entry_le

private theorem exp_shift {𝕂 ι : Type} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕂) (c : 𝕂) :
    NormedSpace.exp (M + c • 1) = NormedSpace.exp c • NormedSpace.exp M := by
  have hc : Commute (algebraMap 𝕂 (Matrix ι ι 𝕂) c) M := Algebra.commutes c M
  have h := NormedSpace.exp_add_of_commute hc
  rw [← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def] at h
  rw [add_comm, ← Algebra.algebraMap_eq_smul_one]
  exact h

/-- A common real diagonal need not be nonnegative. Shift it in both generators. -/
theorem norm_exp_entry_le_realDiag {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (P : Matrix ι ι ℝ)
    (hd : ∀ i, M i i = (P i i : ℂ)) (ho : ∀ i j, i ≠ j → ‖M i j‖ ≤ P i j)
    (i j : ι) : ‖(NormedSpace.exp M) i j‖ ≤ (NormedSpace.exp P) i j := by
  let c : ℝ := ∑ k : ι, |P k k|
  have hc (k : ι) : 0 ≤ P k k + c := by
    have h : |P k k| ≤ c := Finset.single_le_sum (f := fun l => |P l l|)
      (fun l _ => abs_nonneg (P l l)) (Finset.mem_univ k)
    linarith [neg_abs_le (P k k)]
  have hshift (k l : ι) : ‖(M + (c : ℂ) • 1) k l‖ ≤ (P + c • 1) k l := by
    by_cases h : k = l
    · subst l
      simp [Matrix.add_apply, Matrix.smul_apply, hd, ← Complex.ofReal_add,
        abs_of_nonneg (hc k)]
    · simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h] using ho k l h
  have h := norm_exp_entry_le _ _ hshift i j
  rw [exp_shift, exp_shift, ← NormedSpace.ofReal_exp_ℝ_ℝ, ← Real.exp_eq_exp_ℝ] at h
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos c)] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos c)

theorem re_trace_exp_le_realDiag {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (P : Matrix ι ι ℝ)
    (hd : ∀ i, M i i = (P i i : ℂ)) (ho : ∀ i j, i ≠ j → ‖M i j‖ ≤ P i j) :
    (Matrix.trace (NormedSpace.exp M)).re ≤ Matrix.trace (NormedSpace.exp P) := by
  simp only [Matrix.trace, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans
    (norm_exp_entry_le_realDiag M P hd ho i i)

#print axioms re_trace_exp_le_realDiag

noncomputable def phaseTwist {ι : Type} (P : Matrix ι ι ℝ) (φ : ι → ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => (P i j : ℂ) * Complex.exp ((φ i j : ℂ) * Complex.I)

/-- Trace diamagnetism for a finite phase-twisted generator. -/
theorem re_trace_exp_phaseTwist_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (φ : ι → ι → ℝ)
    (hd : ∀ i, φ i i = 0) (ho : ∀ i j, i ≠ j → 0 ≤ P i j) :
    (Matrix.trace (NormedSpace.exp (phaseTwist P φ))).re ≤
      Matrix.trace (NormedSpace.exp P) := by
  apply re_trace_exp_le_realDiag
  · intro i
    simp [phaseTwist, hd]
  · intro i j hij
    rw [phaseTwist, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ho i j hij),
      Complex.norm_exp_ofReal_mul_I, mul_one]

#print axioms re_trace_exp_phaseTwist_le

theorem exp_diag_pos_of_offDiag_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (ho : ∀ i j, i ≠ j → 0 ≤ P i j) (i : ι) :
    0 < NormedSpace.exp P i i := by
  let c : ℝ := ∑ k : ι, |P k k|
  let Q : Matrix ι ι ℝ := P + c • 1
  have hQ (k l : ι) : 0 ≤ Q k l := by
    by_cases h : k = l
    · subst l
      have hb : |P k k| ≤ c := Finset.single_le_sum (f := fun l => |P l l|)
        (fun l _ => abs_nonneg (P l l)) (Finset.mem_univ k)
      have hc : 0 ≤ P k k + c := by linarith [neg_abs_le (P k k)]
      simpa [Q, Matrix.add_apply, Matrix.smul_apply] using hc
    · simpa [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h] using ho k l h
  have hn (n : ℕ) : 0 ≤ (n.factorial⁻¹ : ℝ) * (Q ^ n) i i :=
    mul_nonneg (by positivity) ((norm_nonneg _).trans
      (norm_pow_entry_le 0 Q (by simpa using hQ) n i i))
  have hsum : 1 ≤ NormedSpace.exp Q i i := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (exp_hasSum Q i i) ?_
    apply Filter.eventually_atTop.2
    refine ⟨{0}, fun s hs => ?_⟩
    have hz : 0 ∈ s := hs (Finset.mem_singleton_self 0)
    simpa using Finset.single_le_sum (f := fun n : ℕ => (n.factorial⁻¹ : ℝ) * (Q ^ n) i i)
      (fun j _ => hn j) hz
  change 1 ≤ NormedSpace.exp (P + c • 1) i i at hsum
  rw [exp_shift, ← Real.exp_eq_exp_ℝ, Matrix.smul_apply, smul_eq_mul] at hsum
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hsum) (Real.exp_pos c).le

#print axioms exp_diag_pos_of_offDiag_nonneg

end Bec
