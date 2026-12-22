import Mathlib

/-! Quantitative form of `(1 + w/M)^M → e^w`, for products. -/

open Finset

namespace LeeYang

theorem one_add_pow_bound (w : ℂ) {M : ℕ} (hM : 0 < M) :
    ‖(1 + w / M) ^ M‖ ≤ Real.exp ‖w‖ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [norm_pow]
  have h1 : ‖1 + w / M‖ ≤ Real.exp (‖w‖ / M) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, Complex.norm_natCast, add_comm]; exact Real.add_one_le_exp _
  calc ‖1 + w / M‖ ^ M ≤ Real.exp (‖w‖ / M) ^ M := pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = Real.exp ‖w‖ := by rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem pow_sub_pow_bound {a b : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hρ : 1 ≤ ρ) (M : ℕ) :
    ‖a ^ M - b ^ M‖ ≤ M * ‖a - b‖ * ρ ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h0 : 0 ≤ ρ := zero_le_one.trans hρ
    have e : a ^ (M + 1) - b ^ (M + 1) = a ^ M * (a - b) + (a ^ M - b ^ M) * b := by ring
    rw [e]
    have h1 : ‖a ^ M‖ ≤ ρ ^ (M + 1) := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans (pow_le_pow_right₀ hρ (Nat.le_succ _))
    calc _ ≤ ‖a ^ M‖ * ‖a - b‖ + ‖a ^ M - b ^ M‖ * ‖b‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ρ ^ (M + 1) * ‖a - b‖ + (M * ‖a - b‖ * ρ ^ M) * ρ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

theorem exp_approx (w : ℂ) {M : ℕ} (hM : 0 < M) :
    ‖(1 + w / M) ^ M - Complex.exp w‖ ≤ ‖w‖ ^ 2 / M * Real.exp (2 * ‖w‖) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hn : ‖w / M‖ = ‖w‖ / M := by rw [norm_div, Complex.norm_natCast]
  set ρ := Real.exp (‖w‖ / M) with hρ
  have h1 : ‖1 + w / M‖ ≤ ρ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, hn, add_comm]; exact Real.add_one_le_exp _
  have h2 : ‖Complex.exp (w / M)‖ ≤ ρ := by
    rw [hρ, ← hn]; exact Complex.norm_exp_le_exp_norm _
  have h3 : ‖(1 + w / M) - Complex.exp (w / M)‖ ≤ (‖w‖ / M) ^ 2 * ρ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (w / M) 2
    rw [norm_sub_rev, ← hn, hρ, ← hn]
    simpa [sum_range_succ] using this
  have h4 : Complex.exp w = Complex.exp (w / M) ^ M := by
    rw [← Complex.exp_nat_mul]; congr 1; field_simp
  have h5 : ρ ^ M = Real.exp ‖w‖ := by rw [hρ, ← Real.exp_nat_mul]; congr 1; field_simp
  have h6 : ρ ≤ Real.exp ‖w‖ :=
    Real.exp_le_exp.2 (div_le_self (norm_nonneg _) hM1)
  rw [h4]
  calc _ ≤ M * ‖(1 + w / M) - Complex.exp (w / M)‖ * ρ ^ M :=
        pow_sub_pow_bound h1 h2 (Real.one_le_exp (by positivity)) M
    _ ≤ M * ((‖w‖ / M) ^ 2 * Real.exp ‖w‖) * Real.exp ‖w‖ := by
        rw [h5]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM'.le) (Real.exp_pos _).le
        exact h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    _ = _ := by rw [two_mul, Real.exp_add]; field_simp

theorem prod_approx {κ : Type*} (s : Finset κ) (w : κ → ℂ) {M : ℕ} (hM : 0 < M) :
    ‖∏ k ∈ s, (1 + w k / M) ^ M - Complex.exp (∑ k ∈ s, w k)‖ ≤
      (∑ k ∈ s, ‖w k‖) ^ 2 / M * Real.exp (2 * ∑ k ∈ s, ‖w k‖) := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, Complex.exp_add]
    set P := ∏ k ∈ s, (1 + w k / M) ^ M
    set u := ‖w a‖
    set S := ∑ k ∈ s, ‖w k‖
    have hu : 0 ≤ u := norm_nonneg _
    have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
    have hP : ‖P‖ ≤ Real.exp S := by
      rw [norm_prod, Real.exp_sum]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => one_add_pow_bound (w k) hM
    have e : (1 + w a / M) ^ M * P - Complex.exp (w a) * Complex.exp (∑ k ∈ s, w k) =
        ((1 + w a / M) ^ M - Complex.exp (w a)) * P +
          Complex.exp (w a) * (P - Complex.exp (∑ k ∈ s, w k)) := by ring
    rw [e]
    have h1 := exp_approx (w a) hM
    have h2 : ‖Complex.exp (w a)‖ ≤ Real.exp u := Complex.norm_exp_le_exp_norm _
    have hS2 : Real.exp S ≤ Real.exp (2 * S) := Real.exp_le_exp.2 (by linarith)
    have hu2 : Real.exp u ≤ Real.exp (2 * u) := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ (u ^ 2 / M * Real.exp (2 * u)) * Real.exp (2 * S) +
          Real.exp (2 * u) * (S ^ 2 / M * Real.exp (2 * S)) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul h1 (hP.trans hS2) (norm_nonneg _) (by positivity))
            (mul_le_mul (h2.trans hu2) ih (norm_nonneg _) (by positivity))
      _ = (u ^ 2 + S ^ 2) / M * Real.exp (2 * (u + S)) := by
          rw [mul_add, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact div_le_div_of_nonneg_right (by nlinarith) hM'.le

end LeeYang
