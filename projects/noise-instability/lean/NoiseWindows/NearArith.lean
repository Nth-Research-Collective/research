import NoiseWindows.System

/-!
# Inequalities for real numbers used near the slow set
-/

noncomputable section

namespace NoiseWindows

open Complex St

/-! ### Two inequalities for real numbers -/

/-- `σ` lies in the `n`-th window. -/
def Win (n : ℕ) (σ : ℝ) : Prop := |σ - 1 / n| ≤ 1 / (1000 * (n : ℝ) ^ 2)

lemma Win.bounds {n : ℕ} {σ : ℝ} (hn : 1 ≤ n) (h : Win n σ) :
    0 < σ ∧ |n * σ - 1| ≤ 1 / (1000 * n) ∧ 999 / 1000 ≤ n * σ ∧ n * σ ≤ 1001 / 1000 ∧ σ ≤ 1001 / 1000 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : |n * σ - 1| ≤ 1 / (1000 * n) := by
    have e : (n : ℝ) * σ - 1 = n * (σ - 1 / n) := by field_simp
    rw [e, abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |σ - 1 / n| ≤ n * (1 / (1000 * (n : ℝ) ^ 2)) := by gcongr; exact h
      _ = _ := by field_simp
  have h2 : 1 / (1000 * (n : ℝ)) ≤ 1 / 1000 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h3 := abs_le.1 (h1.trans h2)
  have h4 : 0 < σ := by
    by_contra hc; push_neg at hc
    nlinarith
  exact ⟨h4, h1, by linarith, by linarith, by nlinarith⟩

lemma arith_in {n : ℕ} {σ M u : ℝ} (hn : 1 ≤ n) (h : Win n σ) (hM : 1 ≤ M)
    (hu : |u - σ ^ 2| ≤ σ ^ 3 / 500) (hQ : |M * (M ^ 2 * u - 1)| ≤ 18 / 100) : |M - n| ≤ 1 / 5 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.bounds hn
  have hu' := abs_le.1 hu
  have hQ' := abs_le.1 hQ
  set x := M * σ with hx
  have hx0 : 0 < x := by positivity
  have a1 : M ^ 2 * u ≤ 118 / 100 := by nlinarith
  have a2 : 99 / 100 * σ ^ 2 ≤ u := by nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) h0.le]
  have a3 : x ^ 2 ≤ 1192 / 1000 := by
    have : M ^ 2 * (99 / 100 * σ ^ 2) ≤ M ^ 2 * u := by gcongr
    have e : x ^ 2 = M ^ 2 * σ ^ 2 := by rw [hx, mul_pow]
    rw [e]; linarith
  have a4 : x ≤ 11 / 10 := by nlinarith
  have a5 : x ^ 3 ≤ 1332 / 1000 := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ 1192 / 1000 * (11 / 10) := by gcongr
      _ ≤ _ := by norm_num
  have e1 : M * (M ^ 2 * u - 1) = M * (x ^ 2 - 1) + M ^ 3 * (u - σ ^ 2) := by rw [hx]; ring
  have a6 : |M ^ 3 * (u - σ ^ 2)| ≤ 3 / 1000 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc M ^ 3 * |u - σ ^ 2| ≤ M ^ 3 * (σ ^ 3 / 500) := by gcongr
      _ = x ^ 3 / 500 := by rw [hx]; ring
      _ ≤ _ := by linarith
  have a7 : M * |x ^ 2 - 1| ≤ 183 / 1000 := by
    have : M * (x ^ 2 - 1) = M * (M ^ 2 * u - 1) - M ^ 3 * (u - σ ^ 2) := by linarith
    calc M * |x ^ 2 - 1| = |M * (x ^ 2 - 1)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < M)]
      _ ≤ |M * (M ^ 2 * u - 1)| + |M ^ 3 * (u - σ ^ 2)| := by rw [this]; exact abs_sub _ _
      _ ≤ _ := by linarith
  have e2 : |x ^ 2 - 1| = |x - 1| * (x + 1) := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < x + 1)]
  have a8 : M * |x - 1| ≤ 183 / 1000 := by
    have p : 0 ≤ M * |x - 1| := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ x + 1) p
    rw [e2] at a7; linarith
  have a9 : |x - 1| ≤ 183 / 1000 := (le_mul_of_one_le_left (abs_nonneg _) hM).trans a8
  have b1 : 817 / 1000 ≤ x := by linarith [(abs_le.1 a9).1]
  have b2 : M * |x - 1| ≤ 101 / 1000 := by
    have p : 0 ≤ M * |x - 1| := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : 1817 / 1000 ≤ x + 1) p
    rw [e2] at a7; linarith
  -- multiply by `M σ ≥ .817`
  have c1 : σ * |M - n| ≤ |x - 1| + |n * σ - 1| := by
    calc σ * |M - n| = |(x - 1) - (n * σ - 1)| := by
          rw [show (x - 1) - (n * σ - 1) = σ * (M - n) by rw [hx]; ring, abs_mul, abs_of_pos h0]
      _ ≤ _ := abs_sub _ _
  have c2 : |x - 1| ≤ 125 / 1000 * σ := by
    have : M * |x - 1| ≤ M * (125 / 1000 * σ) := by
      calc M * |x - 1| ≤ 101 / 1000 := b2
        _ ≤ 125 / 1000 * x := by linarith
        _ = _ := by rw [hx]; ring
    exact le_of_mul_le_mul_left this (by linarith)
  have c3 : |n * σ - 1| ≤ 2 / 1000 * σ := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have : σ * |M - n| ≤ σ * (1 / 5) := by linarith
  exact le_of_mul_le_mul_left this h0

lemma arith_out {n : ℕ} {σ M u : ℝ} (hn : 1 ≤ n) (h : Win n σ) (hM : |M - n| ≤ 1 / (1000 * n))
    (hu : |u - σ ^ 2| ≤ σ ^ 3 / 500) : |M * (M ^ 2 * u - 1)| ≤ 1 / 100 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.bounds hn
  set q : ℝ := 1 / (1000 * n) with hq
  have hq0 : 0 < q := by positivity
  have hqn : n * q = 1 / 1000 := by rw [hq]; field_simp
  have hq1 : q ≤ 1 / 1000 := by nlinarith
  have hM' := abs_le.1 hM
  have hM0 : 0 < M := by linarith
  set x := M * σ with hx
  have hx0 : 0 < x := by positivity
  have a1 : |x - 1| ≤ 2002 / 1000 * q := by
    have : x - 1 = σ * (M - n) + (n * σ - 1) := by rw [hx]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos h0]
    have : σ * |M - n| ≤ 1001 / 1000 * q := by gcongr
    linarith
  have a2 : x ≤ 1003 / 1000 := by linarith [(abs_le.1 a1).2]
  have a3 : M * |x - 1| ≤ 201 / 100000 := by
    calc M * |x - 1| ≤ (n + q) * (2002 / 1000 * q) := by gcongr; linarith
      _ = 2002 / 1000 * (n * q) + 2002 / 1000 * (q * q) := by ring
      _ ≤ 2002 / 1000 * (1 / 1000) + 2002 / 1000 * (1 / 1000 * (1 / 1000)) := by rw [hqn]; gcongr
      _ ≤ _ := by norm_num
  have e1 : M * (M ^ 2 * u - 1) = (M * (x - 1)) * (x + 1) + M ^ 3 * (u - σ ^ 2) := by rw [hx]; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have b1 : |M * (x - 1) * (x + 1)| ≤ 201 / 100000 * (2003 / 1000) := by
    rw [abs_mul, abs_mul, abs_of_pos hM0, abs_of_pos (by linarith : 0 < x + 1)]
    gcongr; linarith
  have b2 : |M ^ 3 * (u - σ ^ 2)| ≤ (1003 / 1000) ^ 3 / 500 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc M ^ 3 * |u - σ ^ 2| ≤ M ^ 3 * (σ ^ 3 / 500) := by gcongr
      _ = x ^ 3 / 500 := by rw [hx]; ring
      _ ≤ _ := by gcongr
  refine (add_le_add b1 b2).trans (by norm_num)

/-- `∏ (1+aᵢ)⁻¹ ≥ 1 - ∑ aᵢ`. -/
lemma prod_inv_ge {I : Type*} (T : Finset I) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    1 - ∑ i ∈ T, a i ≤ ∏ i ∈ T, (1 + a i)⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : 1 - a i ≤ (1 + a i)⁻¹ := by
      rw [← sub_nonneg]
      have : (1 + a i)⁻¹ - (1 - a i) = a i ^ 2 * (1 + a i)⁻¹ := by
        have : 1 + a i ≠ 0 := by linarith [ha i]
        field_simp; ring
      rw [this]; have := ha i; positivity
    have h2 : 0 < (1 + a i)⁻¹ := by have := ha i; positivity
    have h3 : (1 + a i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ha i])
    have h4 := Finset.sum_nonneg fun j (_ : j ∈ T) => ha j
    nlinarith

variable {J : Type*} [Fintype J]

/-- A polynomial is Lipschitz with polynomial constant. -/
lemma poly_lip (P : MvPolynomial J ℤ) : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ (Λ η : ℝ) (v w : J → ℝ),
    1 ≤ Λ → (∀ j, |v j| ≤ Λ) → (∀ j, |w j| ≤ Λ) → (∀ j, |v j - w j| ≤ η) → 0 ≤ η →
      |MvPolynomial.aeval v P| ≤ C * Λ ^ q ∧
      |MvPolynomial.aeval v P - MvPolynomial.aeval w P| ≤ C * Λ ^ q * η := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|(a : ℝ)|, 0, abs_nonneg _, fun Λ η v w _ _ _ _ hη => ?_⟩
    simp only [MvPolynomial.aeval_C, sub_self, abs_zero, pow_zero, mul_one]
    exact ⟨le_of_eq (by simp), by positivity⟩
  | add p q hp hq =>
    obtain ⟨C, k, hC, h⟩ := hp
    obtain ⟨C', k', hC', h'⟩ := hq
    refine ⟨C + C', k + k', by positivity, fun Λ η v w h1 h2 h3 h4 hη => ?_⟩
    have a := h Λ η v w h1 h2 h3 h4 hη
    have a' := h' Λ η v w h1 h2 h3 h4 hη
    have b : C * Λ ^ k ≤ C * Λ ^ (k + k') := by gcongr <;> omega
    have b' : C' * Λ ^ k' ≤ C' * Λ ^ (k + k') := by gcongr <;> omega
    have c := mul_le_mul_of_nonneg_right b hη
    have c' := mul_le_mul_of_nonneg_right b' hη
    rw [map_add, map_add]
    refine ⟨(abs_add_le _ _).trans (by linarith [a.1, a'.1]), ?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [a.2, a'.2])
  | mul_X p j hp =>
    obtain ⟨C, k, hC, h⟩ := hp
    refine ⟨2 * C, k + 1, by positivity, fun Λ η v w h1 h2 h3 h4 hη => ?_⟩
    have a := h Λ η v w h1 h2 h3 h4 hη
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hΛ : 0 ≤ Λ := by linarith
    have x0 : 0 ≤ C * Λ ^ k := by positivity
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      calc _ ≤ C * Λ ^ k * Λ := by gcongr; exacts [a.1, h2 j]
        _ ≤ _ := by rw [pow_succ]; nlinarith [mul_nonneg x0 hΛ]
    · have e : MvPolynomial.aeval v p * v j - MvPolynomial.aeval w p * w j
          = MvPolynomial.aeval v p * (v j - w j)
            + (MvPolynomial.aeval v p - MvPolynomial.aeval w p) * w j := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have y1 : |MvPolynomial.aeval v p| * |v j - w j| ≤ C * Λ ^ k * η := by
        gcongr; exacts [a.1, h4 j]
      have y2 : |MvPolynomial.aeval v p - MvPolynomial.aeval w p| * |w j| ≤ C * Λ ^ k * η * Λ := by
        gcongr; exacts [a.2, h3 j]
      have y3 : C * Λ ^ k * η ≤ C * Λ ^ k * η * Λ := le_mul_of_one_le_right (by positivity) h1
      calc _ ≤ C * Λ ^ k * η * Λ + C * Λ ^ k * η * Λ := by linarith
        _ = _ := by rw [pow_succ]; ring

end NoiseWindows
