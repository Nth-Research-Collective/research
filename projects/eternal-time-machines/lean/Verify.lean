import Challenge
import Solution

example : Challenge.frozen := @Solution.answer

-- A nondegenerate point in each quantified domain.
example : (1 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1/2 ∧ (1/2 : ℝ) ≤ 1 := by norm_num
example : (0 : ℝ) ≤ 1/2 ∧ (1/2 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1/2 ∧ (1/2 : ℝ) ≤ 1 := by
  norm_num

-- A false amplitude at an admissible input does not satisfy the criterion.
example : ¬ (4 * Challenge.flatC 3 0 < 16^2 * (Challenge.flatD 3 0)^2) := by
  norm_num [Challenge.flatC, Challenge.flatD]

#print axioms Solution.flatMargin
#print axioms Solution.warpedMargin
#print axioms Solution.answer
