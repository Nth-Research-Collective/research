import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Matrices with nonnegative entries, and generators with nonnegative off-diagonal entries. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators
open Matrix

namespace Bec.Cone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every entry is a nonnegative real number. -/
def Nn (T : Matrix n n ℂ) : Prop := ∀ p q, 0 ≤ T p q

/-- Real diagonal and nonnegative off-diagonal entries. -/
def Metzler (T : Matrix n n ℂ) : Prop := (∀ p, (T p p).im = 0) ∧ ∀ p q, p ≠ q → 0 ≤ T p q

omit [Fintype n] [DecidableEq n] in
theorem Nn.metzler {T : Matrix n n ℂ} (h : Nn T) : Metzler T :=
  ⟨fun p => ((Complex.le_def.mp (h p p)).2).symm, fun p q _ => h p q⟩

omit [Fintype n] [DecidableEq n] in
theorem Nn.add {S T : Matrix n n ℂ} (hS : Nn S) (hT : Nn T) : Nn (S + T) :=
  fun p q => add_nonneg (hS p q) (hT p q)

omit [DecidableEq n] in
theorem Nn.mul {S T : Matrix n n ℂ} (hS : Nn S) (hT : Nn T) : Nn (S * T) := fun p q => by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hS p r) (hT r q)

omit [Fintype n] in
theorem Nn.one : Nn (1 : Matrix n n ℂ) := fun p q => by
  rw [Matrix.one_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

omit [Fintype n] [DecidableEq n] in
theorem Nn.smul {T : Matrix n n ℂ} (hT : Nn T) {c : ℂ} (hc : 0 ≤ c) : Nn (c • T) :=
  fun p q => mul_nonneg hc (hT p q)

theorem Nn.pow {T : Matrix n n ℂ} (hT : Nn T) (k : ℕ) : Nn (T ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Nn.one
  | succ k ih => rw [pow_succ]; exact ih.mul hT

omit [DecidableEq n] in
theorem Nn.trace {T : Matrix n n ℂ} (hT : Nn T) : 0 ≤ trace T :=
  Finset.sum_nonneg fun p _ => hT p p

theorem exp_entry_hasSum (T : Matrix n n ℂ) (p q : n) :
    HasSum (fun k : ℕ => (k.factorial⁻¹ : ℂ) * (T ^ k) p q) ((NormedSpace.exp T) p q) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  let e : Matrix n n ℂ →+ ℂ := ⟨⟨fun A => A p q, rfl⟩, fun _ _ => rfl⟩
  exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) T).hasSum.map e (continuous_apply_apply p q)

private theorem fact_nonneg (k : ℕ) : (0 : ℂ) ≤ (k.factorial⁻¹ : ℂ) := by
  have h : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := by positivity
  have := Complex.zero_le_real.mpr h
  simpa using this

/-- One term of the exponential series bounds an entry of the exponential from below. -/
theorem Nn.exp_ge {T : Matrix n n ℂ} (hT : Nn T) (k : ℕ) (p q : n) :
    (k.factorial⁻¹ : ℂ) * (T ^ k) p q ≤ (NormedSpace.exp T) p q := by
  have h := exp_entry_hasSum T p q
  exact h.summable.le_tsum k (fun j _ => mul_nonneg (fact_nonneg j) (hT.pow j p q)) |>.trans_eq
    h.tsum_eq

theorem Nn.exp {T : Matrix n n ℂ} (hT : Nn T) : Nn (NormedSpace.exp T) := fun p q =>
  (mul_nonneg (fact_nonneg 0) (hT.pow 0 p q)).trans (hT.exp_ge 0 p q)

theorem exp_shift (T : Matrix n n ℂ) (c : ℂ) :
    NormedSpace.exp (T + c • 1) = NormedSpace.exp c • NormedSpace.exp T := by
  have hc : Commute (algebraMap ℂ (Matrix n n ℂ) c) T := Algebra.commutes c T
  have h := NormedSpace.exp_add_of_commute hc
  rw [← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def] at h
  rw [add_comm, ← Algebra.algebraMap_eq_smul_one]
  exact h

/-- A generator becomes entrywise nonnegative after a real shift. -/
theorem Metzler.exists_shift {T : Matrix n n ℂ} (hT : Metzler T) :
    ∃ c : ℝ, Nn (T + (c : ℂ) • 1) := by
  refine ⟨∑ k, |(T k k).re|, fun p q => ?_⟩
  by_cases h : p = q
  · subst q
    have h₁ : |(T p p).re| ≤ ∑ k, |(T k k).re| :=
      Finset.single_le_sum (f := fun k => |(T k k).re|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ p)
    have h₂ := neg_abs_le (T p p).re
    rw [Complex.le_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im, hT.1 p, add_zero]
    exact ⟨by linarith, trivial⟩
  · simpa [Matrix.one_apply_ne h] using hT.2 p q h

theorem exp_of_shift (T : Matrix n n ℂ) (c : ℝ) :
    NormedSpace.exp T = ((Real.exp (-c) : ℝ) : ℂ) • NormedSpace.exp (T + (c : ℂ) • 1) := by
  rw [exp_shift, smul_smul, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, ← Complex.exp_add]
  simp

theorem Metzler.exp {T : Matrix n n ℂ} (hT : Metzler T) : Nn (NormedSpace.exp T) := by
  obtain ⟨c, hc⟩ := hT.exists_shift
  rw [exp_of_shift T c]
  exact hc.exp.smul (Complex.zero_le_real.mpr (Real.exp_pos _).le)

/-- Positive entries along a path give a positive entry of the exponential. -/
theorem Metzler.exp_pos_of_path {T : Matrix n n ℂ} (hT : Metzler T) {p q : n}
    (h : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) p q) :
    0 < (NormedSpace.exp T) p q := by
  obtain ⟨c, hc⟩ := hT.exists_shift
  have hk : ∃ k : ℕ, 0 < ((T + (c : ℂ) • 1) ^ k) p q := by
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hab ih =>
      rename_i a b _
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun r => ((T + (c : ℂ) • 1) ^ k) p r * (T + (c : ℂ) • 1) r b)
        (fun r _ => mul_nonneg (hc.pow k p r) (hc r b)) (Finset.mem_univ a))
      refine mul_pos hk ?_
      simpa [Matrix.one_apply_ne hab.1] using hab.2
  obtain ⟨k, hk⟩ := hk
  rw [exp_of_shift T c, Matrix.smul_apply, smul_eq_mul]
  refine mul_pos (Complex.zero_lt_real.mpr (Real.exp_pos _)) (lt_of_lt_of_le ?_ (hc.exp_ge k p q))
  refine mul_pos ?_ hk
  have : (0 : ℝ) < (k.factorial : ℝ)⁻¹ := by positivity
  simpa using Complex.zero_lt_real.mpr this

theorem Metzler.trace_exp_pos [Nonempty n] {T : Matrix n n ℂ} (hT : Metzler T) :
    0 < Matrix.trace (NormedSpace.exp T) :=
  Finset.sum_pos (fun _ _ => hT.exp_pos_of_path .refl) Finset.univ_nonempty

omit [Fintype n] [DecidableEq n] in
theorem Metzler.add {S T : Matrix n n ℂ} (hS : Metzler S) (hT : Metzler T) : Metzler (S + T) :=
  ⟨fun p => by simp [hS.1 p, hT.1 p], fun p q h => add_nonneg (hS.2 p q h) (hT.2 p q h)⟩

omit [Fintype n] [DecidableEq n] in
theorem Metzler.zero : Metzler (0 : Matrix n n ℂ) := ⟨fun _ => rfl, fun _ _ _ => le_rfl⟩

omit [Fintype n] [DecidableEq n] in
theorem Metzler.sum {ι : Type*} (s : Finset ι) {T : ι → Matrix n n ℂ}
    (h : ∀ i ∈ s, Metzler (T i)) : Metzler (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Metzler.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype n] [DecidableEq n] in
theorem Metzler.smul {T : Matrix n n ℂ} (hT : Metzler T) {c : ℝ} (hc : 0 ≤ c) :
    Metzler ((c : ℂ) • T) :=
  ⟨fun p => by simp [hT.1 p],
    fun p q h => mul_nonneg (Complex.zero_le_real.mpr hc) (hT.2 p q h)⟩

omit [Fintype n] in
theorem Metzler.diagonal (d : n → ℝ) : Metzler (Matrix.diagonal fun p => (d p : ℂ)) :=
  ⟨fun p => by simp, fun p q h => by simp [Matrix.diagonal_apply_ne _ h]⟩

end Bec.Cone

#print axioms Bec.Cone.Metzler.exp
#print axioms Bec.Cone.Metzler.exp_pos_of_path
#print axioms Bec.Cone.Metzler.trace_exp_pos
