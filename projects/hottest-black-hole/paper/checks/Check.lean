import Challenge
import Solution

set_option warningAsError true

namespace Check

example : Challenge.frozen := @Solution.answer

-- Schwarzschild with horizon radius 1: every premise holds at equality.
theorem schwarzschild_inputs :
    0 < (4 * Real.pi) ∧ 0 < (1 / 2 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
    16 * Real.pi * (1 / 2 : ℝ) ^ 2 ≤ (4 * Real.pi) * (max (1 : ℝ) 0) ^ 2 ∧
    (4 * Real.pi) * (1 : ℝ) = 4 * Real.pi * (1 - ((0 : ℕ) : ℝ)) - 0 - 0 := by
  exact ⟨by positivity, by norm_num, le_rfl, le_rfl,
    (show _ ≤ _ by have h : 0 ≤ Real.pi := Real.pi_pos.le; norm_num; linarith),
    by norm_num⟩

-- A doubled surface gravity at the same area fails the optical input.
example : ¬ (16 * Real.pi * (1 : ℝ) ^ 2 ≤ (4 * Real.pi) * (max (1 : ℝ) 0) ^ 2) := by
  have h := Real.pi_pos
  norm_num
  linarith

#print axioms Solution.answer
#print axioms schwarzschild_inputs

end Check
