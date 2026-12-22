import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Solution

theorem answer (A κ lam B C : ℝ) (genus : ℕ)
    (hA : 0 < A) (hκ : 0 < κ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcount : 16 * Real.pi * κ ^ 2 ≤ A * (max lam 0) ^ 2)
    (hgb : A * lam = 4 * Real.pi * (1 - (genus : ℝ)) - B - C) :
    0 < lam ∧ genus = 0 ∧
    κ * Real.sqrt (A / Real.pi) ≤ 1 - (B + C) / (4 * Real.pi) ∧
    κ ^ 2 * A ≤ Real.pi ∧
    (κ ^ 2 * A = Real.pi → B = 0 ∧ C = 0 ∧ A * lam = 4 * Real.pi) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hfour : 0 < 4 * Real.pi := by positivity
  have h16 : 0 < 16 * Real.pi := by positivity
  have hlam : 0 < lam := by
    by_contra! h
    rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hcount
    exact (not_le_of_gt (mul_pos h16 (pow_pos hκ 2))) hcount
  have hAlam : 0 < A * lam := mul_pos hA hlam
  have hg : genus = 0 := by
    by_contra h
    have hn : 1 ≤ genus := Nat.one_le_iff_ne_zero.mpr h
    have hr : (1 : ℝ) ≤ (genus : ℝ) := by exact_mod_cast hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hfour.le (sub_nonpos.mpr hr)
    linarith
  simp only [hg, Nat.cast_zero, sub_zero, mul_one] at hgb
  have hupper : A * lam ≤ 4 * Real.pi := by linarith
  rw [max_eq_left hlam.le] at hcount
  have hscaled : 16 * Real.pi * (κ ^ 2 * A) ≤ (A * lam) ^ 2 := calc
    _ = A * (16 * Real.pi * κ ^ 2) := by ring
    _ ≤ A * (A * lam ^ 2) := mul_le_mul_of_nonneg_left hcount hA.le
    _ = _ := by ring
  have hsqUpper : (A * lam) ^ 2 ≤ (4 * Real.pi) ^ 2 :=
    (sq_le_sq₀ hAlam.le hfour.le).mpr hupper
  have htemp : κ ^ 2 * A ≤ Real.pi := by
    have hu : 16 * Real.pi * (κ ^ 2 * A) ≤ 16 * Real.pi * Real.pi := calc
      _ ≤ (A * lam) ^ 2 := hscaled
      _ ≤ (4 * Real.pi) ^ 2 := hsqUpper
      _ = _ := by ring
    exact le_of_not_gt fun h => (not_lt_of_ge hu) (mul_lt_mul_of_pos_left h h16)
  have hnormSq : (4 * Real.pi * (κ * Real.sqrt (A / Real.pi))) ^ 2 =
      16 * Real.pi * (κ ^ 2 * A) := calc
    _ = 16 * Real.pi ^ 2 * κ ^ 2 * (Real.sqrt (A / Real.pi)) ^ 2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (div_nonneg hA.le hp.le)]
      field_simp
  have hnorm : 4 * Real.pi * (κ * Real.sqrt (A / Real.pi)) ≤ A * lam :=
    (sq_le_sq₀ (by positivity) hAlam.le).mp (hnormSq ▸ hscaled)
  have hrefine : κ * Real.sqrt (A / Real.pi) ≤ 1 - (B + C) / (4 * Real.pi) := calc
    _ ≤ A * lam / (4 * Real.pi) := (le_div_iff₀ hfour).mpr (by
      rw [mul_comm]
      exact hnorm)
    _ = _ := by rw [hgb]; field_simp; ring
  refine ⟨hlam, hg, hrefine, htemp, ?_⟩
  intro heq
  have hlowerSq : (4 * Real.pi) ^ 2 ≤ (A * lam) ^ 2 := calc
    _ = 16 * Real.pi * (κ ^ 2 * A) := by rw [heq]; ring
    _ ≤ _ := hscaled
  have hAlamEq : A * lam = 4 * Real.pi :=
    le_antisymm hupper ((sq_le_sq₀ hfour.le hAlam.le).mp hlowerSq)
  exact ⟨by linarith, by linarith, hAlamEq⟩

end Solution
