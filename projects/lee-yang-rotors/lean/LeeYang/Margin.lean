import LeeYang.Ball

/-! A quantitative form of "the closed Lie ball shrinks into itself". -/

open Finset

namespace LeeYang

variable {m : ℕ}

theorem CBall.norm_sum_le {q : Fin (m + 1) → ℂ} (h : CBall q) : ∑ i, ‖q i‖ ^ 2 ≤ 1 := by
  have h1 := h.1; have h2 := h.2; have h3 := norm_nonneg (∑ i, q i ^ 2)
  nlinarith

theorem CBall.norm_le {q : Fin (m + 1) → ℂ} (h : CBall q) (i : Fin (m + 1)) : ‖q i‖ ≤ 1 := by
  have h1 := single_le_sum (fun j _ => sq_nonneg ‖q j‖) (mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h1.trans h.norm_sum_le)

theorem margin {q : Fin (m + 1) → ℂ} (hq : CBall q) (i : Fin (m + 1)) (r : ℂ) (ρ δ : ℝ)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hρ : ρ ^ 2 = 1 - δ) (hr : ‖r‖ ≤ δ / 32) :
    CBall ((ρ : ℂ) • (q + r • (Pi.single i 1 : Fin (m + 1) → ℂ))) := by
  classical
  set h := ‖r‖ with hh
  have hh0 : 0 ≤ h := norm_nonneg _
  set Q := ∑ j, q j ^ 2 with hQ
  set A := ‖Q‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hA1 : A ≤ 1 := hq.1
  have hqi := hq.norm_le i
  set S := q + r • (Pi.single i 1 : Fin (m + 1) → ℂ) with hS
  have hSj : ∀ j, S j = q j + if j = i then r else 0 := by
    intro j; simp [hS, Pi.single_apply]
  have hQS : ∑ j, S j ^ 2 = Q + (2 * q i * r + r ^ 2) := by
    have : ∀ j, S j ^ 2 = q j ^ 2 + if j = i then 2 * q i * r + r ^ 2 else 0 := by
      intro j; rw [hSj]; split_ifs with hj
      · subst hj; ring
      · ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hQ]
  have hPS : ∑ j, ‖S j‖ ^ 2 = ∑ j, ‖q j‖ ^ 2 + (2 * (star (q i) * r).re + h ^ 2) := by
    have : ∀ j, ‖S j‖ ^ 2 = ‖q j‖ ^ 2 + if j = i then 2 * (star (q i) * r).re + h ^ 2 else 0 := by
      intro j; rw [hSj]; split_ifs with hj
      · subst hj
        rw [hh]; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      · simp
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  set P := ∑ j, ‖q j‖ ^ 2 with hP
  have hf : 2 * P ≤ 1 + A ^ 2 := hq.2
  set A' := ‖∑ j, S j ^ 2‖ with hA'
  have hA'0 : 0 ≤ A' := norm_nonneg _
  set D := 1 - A ^ 2 with hD
  have hD0 : 0 ≤ D := by rw [hD]; nlinarith
  -- upper bound for `A'`
  have hup : A' ≤ A + 3 * h := by
    rw [hA', hQS]
    have h1 : ‖2 * q i * r + r ^ 2‖ ≤ 3 * h := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, ← hh]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      nlinarith [mul_nonneg hh0 (sub_nonneg.2 hqi)]
    exact (norm_add_le _ _).trans (by linarith)
  -- the cross term
  have hcross : 4 * (star Q * q i * r).re - 4 * (star (q i) * r).re ≥ -(4 * D * h) := by
    have e1 : 4 * (star Q * q i * r).re - 4 * (star (q i) * r).re =
        4 * ((star Q * q i - star (q i)) * r).re := by
      rw [sub_mul, Complex.sub_re]; ring
    have e2 : ‖star Q * q i - star (q i)‖ ≤ D := by
      have h1 : ∑ j, ‖star Q * q j - star (q j)‖ ^ 2 = P * (1 + A ^ 2) - 2 * A ^ 2 := by
        have h2 : ∀ j, ‖star Q * q j - star (q j)‖ ^ 2 =
            ‖q j‖ ^ 2 * (1 + A ^ 2) - 2 * (star Q * q j ^ 2).re := by
          intro j
          rw [hA, sq (q j)]
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        have h3 : ∑ j, (star Q * q j ^ 2).re = A ^ 2 := by
          rw [← Complex.re_sum, ← mul_sum, ← hQ, hA, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]; simp
        simp only [h2, sum_sub_distrib]
        rw [← mul_sum, h3, ← sum_mul]
      have h4 := single_le_sum (f := fun j => ‖star Q * q j - star (q j)‖ ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      rw [h1] at h4
      refine le_of_sq_le_sq (h4.trans ?_) hD0
      rw [hD]; nlinarith [sq_nonneg (1 - A ^ 2)]
    have e3 := (abs_le.1 (Complex.abs_re_le_norm ((star Q * q i - star (q i)) * r))).1
    rw [norm_mul, ← hh] at e3
    have e4 := mul_le_mul_of_nonneg_right e2 hh0
    rw [e1]; linarith
  -- lower bound for `A'^2`
  have hlow : A' ^ 2 ≥ A ^ 2 + 4 * (star Q * q i * r).re - 2 * h ^ 2 := by
    have e1 : A' ^ 2 = A ^ 2 + 2 * (star Q * (2 * q i * r + r ^ 2)).re +
        ‖2 * q i * r + r ^ 2‖ ^ 2 := by
      rw [hA', hQS, hA]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have e2 : (star Q * (2 * q i * r + r ^ 2)).re =
        2 * (star Q * q i * r).re + (star Q * r ^ 2).re := by
      rw [show star Q * (2 * q i * r + r ^ 2) = ((2 : ℝ) : ℂ) * (star Q * q i * r) + star Q * r ^ 2 by
        push_cast; ring, Complex.add_re, Complex.re_ofReal_mul]
    have e3 := (abs_le.1 (Complex.abs_re_le_norm (star Q * r ^ 2))).1
    rw [norm_mul, norm_star, norm_pow, ← hh, ← hA] at e3
    have e4 : A * h ^ 2 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
    rw [e1, e2]
    nlinarith [sq_nonneg ‖2 * q i * r + r ^ 2‖]
  have hρ1 : ‖∑ j, ((ρ : ℂ) • S) j ^ 2‖ = (1 - δ) * A' := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [norm_mul, ← hρ, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hρ2 : ∑ j, ‖((ρ : ℂ) • S) j‖ ^ 2 = (1 - δ) * ∑ j, ‖S j‖ ^ 2 := by
    rw [← hρ, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hA'2 : A' ^ 2 ≤ A ^ 2 + 15 * h := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hρ1]; nlinarith
  · rw [hρ1, hρ2, hPS]
    -- `f(ρS) = ρ² f(S) + (1-ρ²)(1-ρ² A'²)`
    have k1 : 1 + A' ^ 2 - 2 * (P + (2 * (star (q i) * r).re + h ^ 2)) ≥ -(4 * D * h) - 4 * h ^ 2 := by
      linarith
    have k2 : 1 - (1 - δ) * A' ^ 2 ≥ D / 2 + δ / 2 - 15 * h := by
      have : (1 - δ) * A' ^ 2 ≤ (1 - δ) * (A ^ 2 + 15 * h) :=
        mul_le_mul_of_nonneg_left hA'2 (by linarith)
      have h3 : A ^ 2 = 1 - D := by rw [hD]; ring
      rw [h3] at this
      have hD1 : D ≤ 1 := by rw [hD]; nlinarith [sq_nonneg A]
      have h4 : δ * D ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right hδ2 hD0
      have h5 : 0 ≤ δ * h := mul_nonneg hδ.le hh0
      have h6 : (1 - δ) * (1 - D + 15 * h) = 1 - D + 15 * h - δ + δ * D - 15 * (δ * h) := by ring
      rw [h6] at this
      linarith
    have k3 : (1 - δ) * (-(4 * D * h) - 4 * h ^ 2) ≥ -(4 * D * h) - 4 * h ^ 2 := by
      have : 0 ≤ 4 * D * h + 4 * h ^ 2 := by positivity
      nlinarith
    have k4 := mul_le_mul_of_nonneg_left k1 (by linarith : (0 : ℝ) ≤ 1 - δ)
    have k5 := mul_le_mul_of_nonneg_left k2 hδ.le
    have k6 : D * h ≤ D * (δ / 32) := mul_le_mul_of_nonneg_left hr hD0
    have k7 : h ^ 2 ≤ (δ / 32) ^ 2 := pow_le_pow_left₀ hh0 hr 2
    have k8 : δ * h ≤ δ * (δ / 32) := mul_le_mul_of_nonneg_left hr hδ.le
    have k9 : 0 ≤ D * δ := mul_nonneg hD0 hδ.le
    have k10 : 0 ≤ δ ^ 2 := sq_nonneg δ
    set PS := P + (2 * (star (q i) * r).re + h ^ 2) with hPSdef
    have k11 : 1 + ((1 - δ) * A') ^ 2 - 2 * ((1 - δ) * PS) =
        (1 - δ) * (1 + A' ^ 2 - 2 * PS) + δ * (1 - (1 - δ) * A' ^ 2) := by ring
    have k12 : δ * (D / 2 + δ / 2 - 15 * h) = D * δ / 2 + δ ^ 2 / 2 - 15 * (δ * h) := by ring
    have k13 : (δ / 32) ^ 2 = δ ^ 2 / 1024 := by ring
    have k14 : D * (δ / 32) = D * δ / 32 := by ring
    have k15 : δ * (δ / 32) = δ ^ 2 / 32 := by ring
    have k16 : 4 * D * h = 4 * (D * h) := by ring
    rw [k12] at k5; rw [k13] at k7; rw [k14] at k6; rw [k15] at k8; rw [k16] at k4 k3
    linarith

end LeeYang
