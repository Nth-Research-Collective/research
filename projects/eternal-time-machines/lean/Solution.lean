import Challenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Solution

open Challenge

theorem flatMargin : Challenge.flat := by
  intro s w hs hw hw1
  have hs0 : 0 < s := by linarith
  have hws : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hD0 : 0 ≤ 5 * flatD s 0 - 3*s^3 := by
    by_cases h : s ≤ 18
    · rw [show 5 * flatD s 0 - 3*s^3 = 2*(s-1)*(s-7)^2 + (18-s) by
        unfold flatD; dsimp; ring]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs))
        (sq_nonneg _)) (sub_nonneg.mpr h)
    · rw [show 5 * flatD s 0 - 3*s^3 = 2*(s-1)*((s-8)*(s-6)) + (s+16) by
        unfold flatD; dsimp; ring]
      have h8 : 0 ≤ s - 8 := by linarith
      have h6 : 0 ≤ s - 6 := by linarith
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs))
        (mul_nonneg h8 h6)) (by linarith)
  have hD1 : 0 ≤ 5 * flatD s 1 - 3*s^3 := by
    rw [show 5 * flatD s 1 - 3*s^3 = 17*s^3 by unfold flatD; dsimp; ring]
    positivity
  have hD : 0 ≤ 5 * flatD s w - 3*s^3 := by
    rw [show 5 * flatD s w - 3*s^3 =
        (1-w)*(5 * flatD s 0 - 3*s^3) + w*(5 * flatD s 1 - 3*s^3) by
      unfold flatD; dsimp; ring]
    exact add_nonneg (mul_nonneg hws hD0) (mul_nonneg hw hD1)
  have hC0 : 0 ≤ 481*s^6 - flatC s 0 := by
    rw [show 481*s^6 - flatC s 0 = s^4*(993*s-576) by unfold flatC; dsimp; ring]
    exact mul_nonneg (by positivity) (by linarith)
  have hC1 : 0 ≤ 481*s^6 - flatC s 1 := by
    rw [show 481*s^6 - flatC s 1 = 417*s^6 by unfold flatC; dsimp; ring]
    positivity
  have hC : 0 ≤ 481*s^6 - flatC s w := by
    rw [show 481*s^6 - flatC s w =
        (1-w)*(481*s^6 - flatC s 0) + w*(481*s^6 - flatC s 1) by
      unfold flatC; dsimp; ring]
    exact add_nonneg (mul_nonneg hws hC0) (mul_nonneg hw hC1)
  have hs3 : 0 < s^3 := by positivity
  have hd : 0 < flatD s w := by linarith only [hD, hs3]
  have hplus : 0 ≤ 5 * flatD s w + 3*s^3 := by positivity
  have hd2 := mul_nonneg hD hplus
  have hs6 : 0 < s^6 := by positivity
  exact ⟨hd, by nlinarith only [hd2, hC, hs6]⟩

theorem warpedMargin : Challenge.warped := by
  intro x w hx hx1 hw hw1
  have hws : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hp : 0 < 1 + x := by linarith
  have hA1 : 1 ≤ warpA x := by
    unfold warpA
    apply (le_div_iff₀ hp).2
    nlinarith only [sq_nonneg x]
  have hA2 : warpA x ≤ 3/2 := by
    unfold warpA
    apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+2*x by linarith)]
  have hx2 : 0 ≤ 1-x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) hp.le]
  have hx3 : x^3 ≤ x^2 := by
    nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
  have ht0 : 0 ≤ 2*warpA x + 3*x := by linarith
  have ht1 : 2*warpA x + 3*x ≤ 6 := by linarith
  have ht2 : 0 ≤ 36 - (2*warpA x + 3*x)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1)
      (show 0 ≤ 6 + (2*warpA x + 3*x) by linarith)]
  have hG : 16*x^3 + (1-x^2)*(2*warpA x+3*x)^2 ≤ 36 := by
    nlinarith only [mul_nonneg hx2 ht2, hx3, sq_nonneg x]
  have hV : warpV x w ≤ 96^2 := by
    unfold warpV
    nlinarith only [mul_nonneg hws (sub_nonneg.mpr hG), hw]
  have hU0 : 23/27 ≤ 1-x^2+x^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (3*x-2)) (show 0 ≤ 3*x+1 by linarith)]
  have hU : 256*(23/27) ≤ warpU x w := by
    unfold warpU
    nlinarith only [mul_nonneg hws (sub_nonneg.mpr hU0), hw]
  have hSqrt : Real.sqrt (warpV x w) ≤ 96 := by
    calc
      _ ≤ Real.sqrt ((96 : ℝ)^2) := Real.sqrt_le_sqrt hV
      _ = 96 := Real.sqrt_sq (by norm_num)
  apply max_lt_iff.mpr
  constructor <;> linarith only [hA1, hx1, hU, hSqrt]

theorem answer : Challenge.frozen := ⟨flatMargin, warpedMargin⟩

end Solution
