import NoiseWindows.NearArith

/-!
# What the tests see near the slow set

`near_in`: if the pointers, the variance filter and the last filter are at their targets and the
equation has no solution with first coordinate `n - 1`, the radial rate is negative.
`near_out`: if the frequencies are close to a solution, the radial rate is positive.
-/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J]

/-- The constants `c₀, c₁, p` are large enough for the polynomial `P`. -/
def Tuned (D : Par J) : Prop := 1000 * Fintype.card J ≤ D.c0 ∧ 1000 ≤ D.c0 ∧
  2 * D.c0 ^ 2 ≤ D.c1 ∧
  ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ q + 1 ≤ D.p ∧ 8 * C * D.c0 ≤ D.c1 ∧
    ∀ (Λ η : ℝ) (v w : J → ℝ), 1 ≤ Λ → (∀ j, |v j| ≤ Λ) → (∀ j, |w j| ≤ Λ) →
      (∀ j, |v j - w j| ≤ η) → 0 ≤ η →
      |MvPolynomial.aeval v D.P - MvPolynomial.aeval w D.P| ≤ C * Λ ^ q * η

/-- The constants can be chosen as natural numbers. -/
lemma exists_tuned (P : MvPolynomial J ℤ) (j0 : J) : ∃ c0 c1 p : ℕ, ∀ D : Par J,
    D.c0 = c0 → D.c1 = c1 → D.p = p → D.P = P → Tuned D := by
  obtain ⟨C, q, hC, h⟩ := poly_lip P
  have hk : 1 ≤ Fintype.card J := Fintype.card_pos_iff.2 ⟨j0⟩
  refine ⟨1000 * Fintype.card J, 2 * (1000 * Fintype.card J) ^ 2
    + ⌈8 * C * (1000 * Fintype.card J : ℕ)⌉₊, q + 1, fun D e0 e1 e2 e3 => ?_⟩
  refine ⟨e0 ▸ le_rfl, by rw [e0]; omega, by rw [e0, e1]; omega, C, q, hC, e2 ▸ le_rfl, ?_, ?_⟩
  · rw [e0, e1]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_add_left _ _
  · rw [e3]; exact fun Λ η v w a b c d e => (h Λ η v w a b c d e).2

variable {D : Par J}

lemma Tuned.two_le (h : Tuned D) : 2 ≤ D.c0 := by have := h.2.1; omega
lemma Tuned.one_le (h : Tuned D) : 1 ≤ D.c1 := by
  have h1 := h.2.1; have h2 := h.2.2.1
  have : 1 ≤ D.c0 ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- `Λ = r/g`. -/
def Lam (S : St J) : ℝ := rr S * (gg S)⁻¹

lemma Lc_eq (c0 : ℝ) (S : St J) : Lc c0 S = c0 * Lam S := rfl
lemma one_le_Lam (S : St J) : 1 ≤ Lam S := one_le_ratio S

lemma Lam_eq (S : St J) : Lam S = 1 + ∑ j, lam j S := by
  have h := (gg_pos S).ne'
  unfold Lam lam rr; rw [← Finset.sum_mul, add_mul, mul_inv_cancel₀ h]

/-- `Λ^q L / B` is small. -/
lemma Tuned.ratio (h : Tuned D) (S : St J) {q : ℕ} (hq : q + 1 ≤ D.p) :
    Lam S ^ q * (D.c1 * Lc D.c0 S) ≤ D.c0 * D.B S := by
  have h1 := one_le_Lam S
  have : Lam S ^ (q + 1) ≤ Lam S ^ D.p := pow_le_pow_right₀ h1 hq
  have e : D.B S = D.c1 * Lam S ^ D.p := rfl
  rw [e, Lc_eq]
  calc _ = D.c0 * (D.c1 * Lam S ^ (q + 1)) := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr

lemma one_le_B (h : Tuned D) (S : St J) : 1 ≤ D.B S :=
  one_le_Bc (by exact_mod_cast h.one_le) S

/-- A pointer response of size `≥ 1/2` forces its frequency to be close to an integer. -/
lemma Tuned.near_integer (h : Tuned D) (j : J) (S : St J) (hz : 1 / 2 < ‖D.zs j S‖) :
    ∃ m : ℕ, |m - lam j S| ≤ 2 * Lc D.c0 S / D.B S := by
  by_contra hc; push_neg at hc
  have h0 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h.two_le
  have h1 : (1 : ℝ) ≤ D.c1 := by exact_mod_cast h.one_le
  have hB := one_le_B h S
  have hL := Lc_ge h0 S
  have hη : 0 < 2 * Lc D.c0 S / D.B S := by positivity
  have := norm_zst_off (p := D.p) h0 h1 j S hη fun m => (hc m).le
  have e : Lc D.c0 S / (Bc D.c1 D.p S * (2 * Lc D.c0 S / D.B S)) = 1 / 2 := by
    have e1 : D.B S = Bc D.c1 D.p S := rfl
    rw [← e1]; field_simp
  rw [e] at this
  exact absurd this (not_le.2 hz)

/-- `P` has a zero in `ℕ^J` whose `j₀` coordinate is `n - 1`. -/
def Zero (D : Par J) (n : ℕ) : Prop :=
  ∃ m : J → ℕ, m D.j0 + 1 = n ∧ MvPolynomial.aeval (fun j => (m j : ℤ)) D.P = 0

lemma aeval_cast (P : MvPolynomial J ℤ) (m : J → ℕ) :
    MvPolynomial.aeval (fun j => (m j : ℝ)) P
      = ((MvPolynomial.aeval (fun j => (m j : ℤ)) P : ℤ) : ℝ) := by
  have := MvPolynomial.aeval_algebraMap_apply (A := ℤ) (B := ℝ) (fun j => (m j : ℤ)) P
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, Function.comp_def] at this
  exact this

variable [DecidableEq J]

/-- The three filters are at their targets. -/
structure Settled (D : Par J) (σ : ℝ) (S : St J) : Prop where
  z : ∀ j, ‖zc j S - D.zs j S‖ ≤ 1 / D.c0
  u : |S iu - σ ^ 2| ≤ σ ^ 3 / 500
  y : |S iy - D.f S| ≤ 1 / 10

/-- **Inward.** -/
theorem near_in (h : Tuned D) {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : Win n σ) (hP : ¬ Zero D n)
    {S : St J} (hS : Settled D σ S) : Rf (S iy) ≤ -1 / 2 := by
  have hc0 : (1000 : ℝ) ≤ D.c0 := by exact_mod_cast h.2.1
  have hc1 : (2 : ℝ) * D.c0 ^ 2 ≤ D.c1 := by exact_mod_cast h.2.2.1
  have hc1' : (0 : ℝ) < D.c1 := by have := h.one_le; positivity
  have hf : D.f S ≤ 1 / 4 := by
    by_contra hc; push_neg at hc
    have g01 := ginv_mem S
    have p1 : ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ 1 :=
      Finset.prod_le_one (fun i _ => (factor_mem D i S).1.le) fun i _ => (factor_mem D i S).2
    have p0 : 0 ≤ ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ :=
      Finset.prod_nonneg fun i _ => (factor_mem D i S).1.le
    have p2 : 1 / 4 < ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ := by
      refine hc.trans_le ?_
      exact mul_le_of_le_one_left p0 (by linarith)
    have hQ : ∀ i, |D.Q i S| ≤ 18 / 100 := by
      intro i
      have : ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ (1 + 100 * D.Q i S ^ 2)⁻¹ := by
        classical
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact mul_le_of_le_one_right (factor_mem D i S).1.le
          (Finset.prod_le_one (fun i _ => (factor_mem D i S).1.le) fun i _ => (factor_mem D i S).2)
      have h3 : 1 / 4 < (1 + 100 * D.Q i S ^ 2)⁻¹ := p2.trans_le this
      have h4 : 1 + 100 * D.Q i S ^ 2 < 4 := by
        have h5 : 0 < 1 + 100 * D.Q i S ^ 2 := by positivity
        rw [lt_inv_comm₀ (by norm_num) h5] at h3; linarith
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    -- the pointers have modulus close to one, so all frequencies are close to integers
    have hz : ∀ j, 1 / 2 < ‖D.zs j S‖ := by
      intro j
      have h1 := abs_le.1 (hQ (.inr j))
      have h2 : ‖zc j S‖ ^ 2 = D.Q (.inr j) S + 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zc, Par.Q]; ring
      have h3 : 9 / 10 ≤ ‖zc j S‖ := by
        by_contra hc; push_neg at hc; nlinarith [norm_nonneg (zc j S)]
      have h4 : (1 : ℝ) / D.c0 ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hc0
      have h5 := norm_sub_norm_le (zc j S) (D.zs j S)
      linarith [hS.z j]
    choose m hm using fun j => h.near_integer j S (hz j)
    have hT := h
    obtain ⟨-, -, -, C, q, hC, hq, hCc, hlip⟩ := h
    set η := 2 * Lc D.c0 S / D.B S with hη
    have hB := one_le_B hT S
    have hΛ := one_le_Lam S
    have hL : 0 < Lc D.c0 S := by rw [Lc_eq]; positivity
    have hη0 : 0 ≤ η := by positivity
    have hηq : Lam S ^ q * η ≤ 2 * D.c0 / D.c1 := by
      have := hT.ratio S hq
      rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hc1']
      nlinarith
    have hη1 : η ≤ 1 / 1000 := by
      have h1 : η ≤ Lam S ^ q * η := le_mul_of_one_le_left hη0 (one_le_pow₀ hΛ)
      refine h1.trans (hηq.trans ?_)
      rw [div_le_div_iff₀ hc1' (by norm_num)]
      nlinarith
    have hlamΛ : ∀ j, lam j S + 1 ≤ Lam S := fun j => by have := lam_le j S; unfold Lam; linarith
    have hPm : |MvPolynomial.aeval (fun j => lam j S) D.P
        - MvPolynomial.aeval (fun j => (m j : ℝ)) D.P| ≤ 1 / 4 := by
      refine (hlip (Lam S) η _ _ hΛ (fun j => ?_) (fun j => ?_) (fun j => ?_) hη0).trans ?_
      · rw [abs_of_nonneg (lam_nonneg j S)]; linarith [hlamΛ j]
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have := (abs_le.1 (hm j)).2; linarith [hlamΛ j]
      · rw [abs_sub_comm]; exact hm j
      · calc C * Lam S ^ q * η = C * (Lam S ^ q * η) := by ring
          _ ≤ C * (2 * D.c0 / D.c1) := by gcongr
          _ = (8 * C * D.c0) / D.c1 / 4 := by ring
          _ ≤ 1 / 4 := by
              gcongr; rw [div_le_one hc1']; exact hCc
    have hP0 : MvPolynomial.aeval (fun j => (m j : ℤ)) D.P = 0 := by
      have h1 := hQ (.inl 0)
      have h2 : |MvPolynomial.aeval (fun j => (m j : ℝ)) D.P| < 1 := by
        have h1' : |MvPolynomial.aeval (fun j => lam j S) D.P| ≤ 18 / 100 := h1
        rw [abs_lt]; have := abs_le.1 hPm; have := abs_le.1 h1'
        constructor <;> linarith
      rw [aeval_cast] at h2
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    -- the first frequency is `n - 1`
    have hMn := arith_in hn hσ (M := 1 + lam D.j0 S) (by linarith [lam_nonneg D.j0 S]) hS.u
      (hQ (.inl 1))
    apply hP
    refine ⟨m, ?_, hP0⟩
    have h1 := abs_le.1 (hm D.j0)
    have h2 := abs_le.1 hMn
    have h3 : |((m D.j0 + 1 : ℕ) : ℝ) - (n : ℝ)| < 1 := by
      push_cast; rw [abs_lt]; constructor <;> linarith
    have h4 : |((m D.j0 + 1 : ℕ) : ℤ) - (n : ℤ)| < 1 := by exact_mod_cast h3
    have := Int.abs_lt_one_iff.1 h4
    omega
  have h1 := (abs_le.1 hS.y).2
  unfold Rf; nlinarith

end NoiseWindows
