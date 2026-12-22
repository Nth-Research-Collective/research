import LeeYang.Defs
import LeeYang.Jet

/-! The Lie ball in algebraic form and its relation to the null cone. -/

open MvPolynomial Finset

namespace LeeYang

variable {m : ℕ}

/-- Algebraic form of the open Lie ball. -/
def Ball (q : Fin (m + 1) → ℂ) : Prop :=
  ‖∑ i, q i ^ 2‖ < 1 ∧ 2 * ∑ i, ‖q i‖ ^ 2 < 1 + ‖∑ i, q i ^ 2‖ ^ 2

/-- Algebraic form of the closed Lie ball. -/
def CBall (q : Fin (m + 1) → ℂ) : Prop :=
  ‖∑ i, q i ^ 2‖ ≤ 1 ∧ 2 * ∑ i, ‖q i‖ ^ 2 ≤ 1 + ‖∑ i, q i ^ 2‖ ^ 2

theorem norm_Q_le (q : Fin (m + 1) → ℂ) : ‖∑ i, q i ^ 2‖ ≤ ∑ i, ‖q i‖ ^ 2 :=
  (norm_sum_le _ _).trans (by simp [norm_pow])

theorem lieNorm_lt_one_iff (q : Fin (m + 1) → ℂ) : lieNorm q < 1 ↔ Ball q := by
  unfold lieNorm Ball
  set A := ∑ i, ‖q i‖ ^ 2
  set B := ‖∑ i, q i ^ 2‖
  have hB : 0 ≤ B := norm_nonneg _
  have hAB : B ≤ A := norm_Q_le q
  rw [Real.sqrt_lt' one_pos, one_pow]
  constructor
  · intro h
    have h1 : Real.sqrt (A ^ 2 - B ^ 2) < 1 - A := by linarith
    have h2 : 0 < 1 - A := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
    rw [Real.sqrt_lt' h2] at h1
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have h3 : A < 1 := by nlinarith
    have : Real.sqrt (A ^ 2 - B ^ 2) < 1 - A := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith

theorem lieNorm_le_one_iff (q : Fin (m + 1) → ℂ) : lieNorm q ≤ 1 ↔ CBall q := by
  unfold lieNorm CBall
  set A := ∑ i, ‖q i‖ ^ 2
  set B := ‖∑ i, q i ^ 2‖
  have hB : 0 ≤ B := norm_nonneg _
  have hAB : B ≤ A := norm_Q_le q
  rw [Real.sqrt_le_left zero_le_one, one_pow]
  constructor
  · intro h
    have h1 : Real.sqrt (A ^ 2 - B ^ 2) ≤ 1 - A := by linarith
    have h2 : 0 ≤ 1 - A := (Real.sqrt_nonneg _).trans h1
    rw [Real.sqrt_le_left h2] at h1
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have h3 : A ≤ 1 := by nlinarith
    have : Real.sqrt (A ^ 2 - B ^ 2) ≤ 1 - A := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith

theorem Ball.cball {q : Fin (m + 1) → ℂ} (h : Ball q) : CBall q := ⟨h.1.le, h.2.le⟩

theorem Xq_none (q : Fin (m + 1) → ℂ) : Xq q none = 1 + ∑ i, q i ^ 2 := rfl
theorem Xq_zero (q : Fin (m + 1) → ℂ) : Xq q (some 0) = 1 - ∑ i, q i ^ 2 := rfl
theorem Xq_succ (q : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : Xq q (some i.succ) = 2 * q i := by
  simp [Xq]

theorem eval_smul_homog {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} {N : ℕ}
    (hP : P.IsHomogeneous N) (c : ℂ) (x : σ → ℂ) : eval (c • x) P = c ^ N * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h1 : d.degree = N := by
    by_contra hne
    exact mem_support_iff.1 hd (hP.coeff_eq_zero hne)
  have h2 : ∏ i ∈ d.support, (c • x) i ^ d i = c ^ N * ∏ i ∈ d.support, x i ^ d i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h1]; rfl
  rw [h2]; ring

/-- Points of the null cone with `x₀ + x₁ ≠ 0` are multiples of `Xq q`. -/
theorem lift_cone (x : Option (Fin (m + 2)) → ℂ)
    (hcone : x (some 0) ^ 2 + ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = x none ^ 2)
    (h : x none + x (some 0) ≠ 0) :
    x = ((x none + x (some 0)) / 2) • Xq fun i => x (some i.succ) / (x none + x (some 0)) := by
  set l := x none + x (some 0) with hl
  have hQ : ∑ i : Fin (m + 1), (x (some i.succ) / l) ^ 2 = (x none - x (some 0)) / l := by
    simp only [div_pow, ← sum_div]
    rw [div_eq_div_iff (pow_ne_zero _ h) h]
    have : ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = (x none - x (some 0)) * l := by
      rw [hl]; linear_combination hcone
    rw [this]; ring
  funext o
  rw [Pi.smul_apply, smul_eq_mul]
  cases o with
  | none => rw [Xq_none, hQ]; field_simp; rw [hl]; ring
  | some j =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Xq_zero, hQ]; field_simp; rw [hl]; ring
    · rw [Xq_succ]; field_simp

theorem lift_norms (x : Option (Fin (m + 2)) → ℂ)
    (hcone : x (some 0) ^ 2 + ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = x none ^ 2)
    (h : x none + x (some 0) ≠ 0) :
    ‖∑ i : Fin (m + 1), (x (some i.succ) / (x none + x (some 0))) ^ 2‖ =
      ‖x none - x (some 0)‖ / ‖x none + x (some 0)‖ ∧
    ∑ i : Fin (m + 1), ‖x (some i.succ) / (x none + x (some 0))‖ ^ 2 =
      (∑ i : Fin (m + 1), ‖x (some i.succ)‖ ^ 2) / ‖x none + x (some 0)‖ ^ 2 := by
  constructor
  · rw [← norm_div]; congr 1
    simp only [div_pow, ← sum_div]
    rw [div_eq_div_iff (pow_ne_zero _ h) h]
    have : ∑ i : Fin (m + 1), x (some i.succ) ^ 2 =
        (x none - x (some 0)) * (x none + x (some 0)) := by linear_combination hcone
    rw [this]; ring
  · simp only [norm_div, div_pow, ← sum_div]

theorem normSq_add_sub (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (b * star a).re ∧
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * star a).re := by
  constructor <;>
  · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring

theorem ball_of_cone (x : Option (Fin (m + 2)) → ℂ)
    (hcone : x (some 0) ^ 2 + ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = x none ^ 2)
    (h1 : 0 < (x (some 0) * star (x none)).re)
    (h2 : ∑ i : Fin (m + 1), ‖x (some i.succ)‖ ^ 2 < ‖x none‖ ^ 2 + ‖x (some 0)‖ ^ 2) :
    x none + x (some 0) ≠ 0 ∧ Ball fun i => x (some i.succ) / (x none + x (some 0)) := by
  obtain ⟨ha, hb⟩ := normSq_add_sub (x none) (x (some 0))
  have hpos : 0 < ‖x none + x (some 0)‖ ^ 2 := by
    rw [ha]; have := sq_nonneg ‖x none‖; have := sq_nonneg ‖x (some 0)‖; linarith
  have hne : x none + x (some 0) ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  have hnp : 0 < ‖x none + x (some 0)‖ := norm_pos_iff.2 hne
  obtain ⟨e1, e2⟩ := lift_norms x hcone hne
  refine ⟨hne, ?_, ?_⟩
  · rw [e1, div_lt_one hnp]
    exact lt_of_pow_lt_pow_left₀ 2 hnp.le (by rw [ha, hb]; linarith)
  · rw [e1, e2, div_pow, ← mul_div_assoc, div_lt_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne',
      ha, hb]
    linarith

theorem cball_of_cone (x : Option (Fin (m + 2)) → ℂ)
    (hcone : x (some 0) ^ 2 + ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = x none ^ 2)
    (hne : x none + x (some 0) ≠ 0)
    (h1 : 0 ≤ (x (some 0) * star (x none)).re)
    (h2 : ∑ i : Fin (m + 1), ‖x (some i.succ)‖ ^ 2 ≤ ‖x none‖ ^ 2 + ‖x (some 0)‖ ^ 2) :
    CBall fun i => x (some i.succ) / (x none + x (some 0)) := by
  obtain ⟨ha, hb⟩ := normSq_add_sub (x none) (x (some 0))
  have hnp : 0 < ‖x none + x (some 0)‖ := norm_pos_iff.2 hne
  have hpos : 0 < ‖x none + x (some 0)‖ ^ 2 := by positivity
  obtain ⟨e1, e2⟩ := lift_norms x hcone hne
  refine ⟨?_, ?_⟩
  · rw [e1, div_le_one hnp]
    exact le_of_sq_le_sq (by rw [ha, hb]; linarith) hnp.le
  · rw [e1, e2, div_pow, ← mul_div_assoc, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne',
      ha, hb]
    linarith

end LeeYang
