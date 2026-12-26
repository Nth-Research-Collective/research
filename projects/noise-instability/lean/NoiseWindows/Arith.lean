import Mathlib

/-! # Real inequalities used to absorb error terms -/

namespace NoiseWindows

/-- `a x³ ≤ A x⁴ + a⁴/A³`. -/
lemma cube_absorb {a x A : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hA : 0 < A) :
    a * x ^ 3 ≤ A * x ^ 4 + a ^ 4 / A ^ 3 := by
  rcases le_total a (A * x) with h | h
  · have : a * x ^ 3 ≤ A * x * x ^ 3 := by gcongr
    have h2 : 0 ≤ a ^ 4 / A ^ 3 := by positivity
    nlinarith
  · have hx' : x ≤ a / A := by rw [le_div_iff₀ hA]; linarith
    have : a * x ^ 3 ≤ a * (a / A) ^ 3 := by gcongr
    have e : a * (a / A) ^ 3 = a ^ 4 / A ^ 3 := by rw [div_pow]; ring
    have h2 : 0 ≤ A * x ^ 4 := by positivity
    linarith

/-- `a x² ≤ A x⁴ + a²/A`. -/
lemma sq_absorb {a x A : ℝ} (hA : 0 < A) : a * x ^ 2 ≤ A * x ^ 4 + a ^ 2 / A := by
  have h : a ^ 2 / A = a ^ 2 * A⁻¹ := by rw [div_eq_mul_inv]
  have h1 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
  have h2 : 0 < A⁻¹ := inv_pos.2 hA
  have key : 0 ≤ A⁻¹ * (A * x ^ 2 - a / 2) ^ 2 := by positivity
  have e : A⁻¹ * (A * x ^ 2 - a / 2) ^ 2
      = (A * A⁻¹) * (A * x ^ 4) - (A * A⁻¹) * (a * x ^ 2) + a ^ 2 / 4 * A⁻¹ := by ring
  rw [e, h1] at key
  rw [h]
  have : 0 ≤ a ^ 2 * A⁻¹ := by positivity
  linarith

lemma sq_three (p q : ℝ) : (1 + (p + q)) ^ 2 ≤ 3 * (1 + p ^ 2 + q ^ 2) := by
  nlinarith [sq_nonneg (1 - p), sq_nonneg (1 - q), sq_nonneg (p - q)]

/-- An error of polynomial size is absorbed by a rate of larger polynomial size. -/
lemma absorb {C r t z A : ℝ} {K N : ℕ} (hr : 1 ≤ r) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hA : r ^ N ≤ A) (hN : 2 * K + 1 ≤ N) :
    42 * (C * r ^ K * (1 + t + z)) ^ 2 / A ≤ 378 * C ^ 2 * (r⁻¹ + t ^ 4 + z ^ 4) := by
  have hr0 : 0 < r := by linarith
  have hri : 0 < r⁻¹ := inv_pos.2 hr0
  have hA0 : 0 < A := lt_of_lt_of_le (pow_pos hr0 _) hA
  have h1 : (1 + t + z) ^ 2 ≤ 9 * (1 + t ^ 4 + z ^ 4) := by
    nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (z ^ 2 - 1), sq_nonneg (t - 1), sq_nonneg (z - 1),
      sq_nonneg (t - z)]
  have h2 : r ^ (2 * K) * r ≤ A := by
    rw [← pow_succ]; exact (pow_le_pow_right₀ hr hN).trans hA
  have h3 : r ^ (2 * K) / A ≤ r⁻¹ := by
    rw [div_le_iff₀ hA0]
    calc r ^ (2 * K) = r⁻¹ * (r ^ (2 * K) * r) := by field_simp
      _ ≤ _ := by gcongr
  have h4 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  calc 42 * (C * r ^ K * (1 + t + z)) ^ 2 / A
      = 42 * C ^ 2 * (r ^ (2 * K) / A) * (1 + t + z) ^ 2 := by rw [pow_mul']; ring
    _ ≤ 42 * C ^ 2 * r⁻¹ * (9 * (1 + t ^ 4 + z ^ 4)) := by gcongr
    _ = 378 * C ^ 2 * (r⁻¹ + r⁻¹ * (t ^ 4 + z ^ 4)) := by ring
    _ ≤ 378 * C ^ 2 * (r⁻¹ + 1 * (t ^ 4 + z ^ 4)) := by gcongr
    _ = _ := by ring

/-- The same for the variance sensor, whose error involves `Z²` and `Z⁴`; here `z = Z²`. -/
lemma absorb_sensor {C r t z A : ℝ} {K : ℕ} (hr : 1 ≤ r) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hA : r ≤ A) :
    42 * (C * (1 + r ^ K * z * (1 + t) + r ^ K * z ^ 2)) ^ 2 / A
      ≤ 630 * C ^ 2 * (r⁻¹ + t ^ 4 + r ^ (4 * K) * z ^ 4) := by
  have hr0 : 0 < r := by linarith
  have hri : 0 < r⁻¹ := inv_pos.2 hr0
  have hA0 : 0 < A := by linarith
  have hAi : A⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hA
  have h4 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hρ : 1 ≤ r ^ K := one_le_pow₀ hr
  have e4 : r ^ (4 * K) = (r ^ K) ^ 4 := by rw [mul_comm, pow_mul]
  rw [e4]
  set ρ := r ^ K
  set w := ρ * z with hw
  have hw0 : 0 ≤ w := by positivity
  have hz2 : ρ * z ^ 2 ≤ w ^ 2 := by
    rw [hw, mul_pow]; nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg z))]
  have e5 : ρ ^ 4 * z ^ 4 = w ^ 4 := by rw [hw, mul_pow]
  rw [e5]
  have h1 : (1 + w * (1 + t) + w ^ 2) ^ 2 ≤ 15 * (1 + t ^ 4 + w ^ 4) := by
    have a1 : w * (1 + t) ≤ 1 / 2 * (w ^ 2 + (1 + t) ^ 2) := by nlinarith [sq_nonneg (w - (1 + t))]
    have a2 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
    have a3 : 1 + w * (1 + t) + w ^ 2 ≤ 2 + t ^ 2 + 3 / 2 * w ^ 2 := by nlinarith
    have a4 : 0 ≤ 1 + w * (1 + t) + w ^ 2 := by positivity
    calc _ ≤ (2 + t ^ 2 + 3 / 2 * w ^ 2) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (w ^ 2 - 1), sq_nonneg (t ^ 2 - w ^ 2)]
  have h2 : (1 + ρ * z * (1 + t) + ρ * z ^ 2) ^ 2 ≤ (1 + w * (1 + t) + w ^ 2) ^ 2 := by
    gcongr
  calc 42 * (C * (1 + ρ * z * (1 + t) + ρ * z ^ 2)) ^ 2 / A
      = 42 * C ^ 2 * A⁻¹ * (1 + ρ * z * (1 + t) + ρ * z ^ 2) ^ 2 := by rw [div_eq_mul_inv]; ring
    _ ≤ 42 * C ^ 2 * r⁻¹ * (15 * (1 + t ^ 4 + w ^ 4)) := by
        gcongr; exact h2.trans h1
    _ = 630 * C ^ 2 * (r⁻¹ + r⁻¹ * (t ^ 4 + w ^ 4)) := by ring
    _ ≤ 630 * C ^ 2 * (r⁻¹ + 1 * (t ^ 4 + w ^ 4)) := by gcongr
    _ = _ := by ring

end NoiseWindows
