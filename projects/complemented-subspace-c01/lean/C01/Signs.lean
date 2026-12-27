import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
set_option linter.all false

/-! # Sums over random signs

The signs are given by a subset `A` of a finite set `s`: the sign at `i` is `+1` for `i ∈ A` and `-1` otherwise. -/

open Finset

namespace C01

variable {ι : Type*} [DecidableEq ι]

/-- The sign of `i`. -/
def sg (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 else -1

lemma sg_sq (A : Finset ι) (i : ι) : sg A i * sg A i = 1 := by unfold sg; split_ifs <;> norm_num
lemma abs_sg (A : Finset ι) (i : ι) : |sg A i| = 1 := by unfold sg; split_ifs <;> simp

/-- The signed sum. -/
def ssum (s : Finset ι) (g : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ s, sg A i * g i

lemma ssum_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (g : ι → ℝ) {A : Finset ι} (hA : A ∈ s.powerset) :
    ssum (insert a s) g A = ssum s g A - g a ∧ ssum (insert a s) g (insert a A) = ssum s g A + g a := by
  have haA : a ∉ A := fun h => ha (mem_powerset.1 hA h)
  have h1 : ∀ i ∈ s, sg (insert a A) i * g i = sg A i * g i := fun i hi => by
    have : i ≠ a := fun h => ha (h ▸ hi)
    simp [sg, this]
  constructor
  · rw [ssum, sum_insert ha, sg, if_neg haA, ssum]; ring
  · rw [ssum, sum_insert ha, sum_congr rfl h1, sg, if_pos (mem_insert_self _ _), ssum]; ring

lemma sum_powerset_insert' {s : Finset ι} {a : ι} (ha : a ∉ s) (g : ι → ℝ) (F : ℝ → ℝ) :
    ∑ A ∈ (insert a s).powerset, F (ssum (insert a s) g A) =
      ∑ A ∈ s.powerset, (F (ssum s g A - g a) + F (ssum s g A + g a)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  exact sum_congr rfl fun A hA => by rw [(ssum_insert ha g hA).1, (ssum_insert ha g hA).2]

lemma second_moment (s : Finset ι) (g : ι → ℝ) : ∑ A ∈ s.powerset, ssum s g A ^ 2 = 2 ^ s.card * ∑ i ∈ s, g i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [ssum]
  | insert a s ha ih =>
    rw [sum_powerset_insert' ha g fun x => x ^ 2, card_insert_of_notMem ha, sum_insert ha,
      sum_congr rfl fun A _ => show (ssum s g A - g a) ^ 2 + (ssum s g A + g a) ^ 2 = 2 * ssum s g A ^ 2 + 2 * g a ^ 2 by ring,
      sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset, nsmul_eq_mul]
    push_cast; ring

lemma fourth_moment (s : Finset ι) (g : ι → ℝ) : ∑ A ∈ s.powerset, ssum s g A ^ 4 ≤ 3 * 2 ^ s.card * (∑ i ∈ s, g i ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [ssum]
  | insert a s ha ih =>
    rw [sum_powerset_insert' ha g fun x => x ^ 4, card_insert_of_notMem ha, sum_insert ha,
      sum_congr rfl fun A _ => show (ssum s g A - g a) ^ 4 + (ssum s g A + g a) ^ 4 =
        2 * ssum s g A ^ 4 + 12 * g a ^ 2 * ssum s g A ^ 2 + 2 * g a ^ 4 by ring,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, second_moment, sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    have h1 : (0 : ℝ) ≤ 2 ^ s.card * g a ^ 4 := by positivity
    rw [pow_succ]
    linear_combination 2 * ih + 4 * h1

/-- Orthogonality of the signs. -/
lemma sum_ssum_mul (s : Finset ι) (g h : ι → ℝ) :
    ∑ A ∈ s.powerset, ssum s g A * ssum s h A = 2 ^ s.card * ∑ i ∈ s, g i * h i := by
  have h1 := second_moment s fun i => g i + h i
  have h2 : ∀ A, ssum s (fun i => g i + h i) A = ssum s g A + ssum s h A := fun A => by
    simp only [ssum, mul_add, sum_add_distrib]
  simp only [h2, add_sq, sum_add_distrib, second_moment, mul_add] at h1
  have h3 : ∑ A ∈ s.powerset, 2 * ssum s g A * ssum s h A = 2 * ∑ A ∈ s.powerset, ssum s g A * ssum s h A := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h4 : ∑ i ∈ s, 2 * g i * h i = 2 * ∑ i ∈ s, g i * h i := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h3, h4] at h1
  linarith

lemma sum_sg_ssum (s : Finset ι) (g : ι → ℝ) {i : ι} (hi : i ∈ s) :
    ∑ A ∈ s.powerset, sg A i * ssum s g A = 2 ^ s.card * g i := by
  have h1 := sum_ssum_mul s (fun j => if j = i then 1 else 0) g
  have h2 : ∀ A, ssum s (fun j => if j = i then 1 else 0) A = sg A i := fun A => by simp [ssum, hi]
  simpa [h2, hi] using h1

/-- Bessel's inequality. -/
lemma bessel (s : Finset ι) (R : Finset ι → ℝ) :
    ∑ i ∈ s, ((2 ^ s.card)⁻¹ * ∑ A ∈ s.powerset, sg A i * R A) ^ 2 ≤ (2 ^ s.card)⁻¹ * ∑ A ∈ s.powerset, R A ^ 2 := by
  set r : ι → ℝ := fun i => (2 ^ s.card)⁻¹ * ∑ A ∈ s.powerset, sg A i * R A with hr
  have hN : (0 : ℝ) < 2 ^ s.card := by positivity
  have h1 : ∑ A ∈ s.powerset, R A * ssum s r A = 2 ^ s.card * ∑ i ∈ s, r i ^ 2 := by
    simp only [ssum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ A ∈ s.powerset, sg A i * R A = 2 ^ s.card * r i := by simp only [hr]; field_simp
    calc ∑ A ∈ s.powerset, R A * (sg A i * r i) = (∑ A ∈ s.powerset, sg A i * R A) * r i := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this]; ring
  have h2 : 0 ≤ ∑ A ∈ s.powerset, (R A - ssum s r A) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ A ∈ s.powerset, (R A - ssum s r A) ^ 2 =
      ∑ A ∈ s.powerset, R A ^ 2 - 2 * ∑ A ∈ s.powerset, R A * ssum s r A + ∑ A ∈ s.powerset, ssum s r A ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h3, h1, second_moment] at h2
  rw [inv_mul_eq_div, le_div_iff₀ hN]
  linarith

end C01
