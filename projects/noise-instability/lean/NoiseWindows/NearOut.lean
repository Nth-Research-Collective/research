import NoiseWindows.Near

/-! # Near a solution the radial rate is positive -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

lemma Rf_ge {y f : ℝ} (h0 : 94 / 100 ≤ f) (h1 : f ≤ 1) (h : |y - f| ≤ 1 / 10) : 4 / 5 ≤ Rf y := by
  have := abs_le.1 h
  unfold Rf; nlinarith

set_option maxHeartbeats 1000000 in
/-- **Outward.** The bound `Λ₀` controls `r/g`. -/
theorem near_out (h : Tuned D) {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : Win n σ) {m : J → ℕ}
    (hm : m D.j0 + 1 = n) (hP : MvPolynomial.aeval (fun j => (m j : ℤ)) D.P = 0) :
    ∃ η g₀ Λ₀ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 1 ≤ Λ₀ ∧ ∀ S : St J, (∀ j, |lam j S - m j| ≤ η) →
      Lam S ≤ Λ₀ ∧ (g₀ ≤ gg S → Settled D σ S → 4 / 5 ≤ Rf (S iy)) := by
  have h0 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h.two_le
  have h1 : (1 : ℝ) ≤ D.c1 := by exact_mod_cast h.one_le
  have hc0 : (1000 : ℝ) ≤ D.c0 := by exact_mod_cast h.2.1
  have hc1 : (2 : ℝ) * D.c0 ^ 2 ≤ D.c1 := by exact_mod_cast h.2.2.1
  have hk : (1000 : ℝ) * (Fintype.card J : ℝ) ≤ D.c0 := by exact_mod_cast h.1
  have hT := h
  obtain ⟨-, -, -, C, q, hC, hq, -, hlip⟩ := h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set k : ℝ := (Fintype.card J : ℝ) with hkdef
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set Λ₀ : ℝ := 2 + ∑ j, (m j : ℝ) with hΛ₀
  have hsm : 0 ≤ ∑ j, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hΛ1 : 1 ≤ Λ₀ := by rw [hΛ₀]; linarith
  set c := (D.c0 : ℝ) * (D.c1 * Λ₀ ^ D.p) with hc
  set d := 100 * (C * Λ₀ ^ q) with hd
  have hcp : 0 ≤ c := by positivity
  have hdp : 0 ≤ d := by positivity
  set N := 2 + k + 1000 * n + c + d with hN
  have hN0 : 0 < N := by positivity
  have small : ∀ a, a ≤ N → 1 / N * a ≤ 1 := fun a ha => by
    rw [one_div, inv_mul_le_iff₀ hN0]; linarith
  have hn0 : 0 ≤ 1000 * (n : ℝ) := by positivity
  have s1 := small 2 (by rw [hN]; linarith)
  have s2 := small k (by rw [hN]; linarith)
  have s3 := small (1000 * n) (by rw [hN]; linarith)
  have s4 := small c (by rw [hN]; linarith)
  have s5 := small d (by rw [hN]; linarith)
  set η := 1 / N with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, D.c0 * Λ₀, Λ₀, hη0, by linarith, hΛ1, fun S hS => ?_⟩
  have hS' := fun j => abs_le.1 (hS j)
  have hΛ : Lam S ≤ Λ₀ := by
    rw [Lam_eq, hΛ₀]
    have : ∑ j, lam j S ≤ ∑ j, ((m j : ℝ) + η) :=
      Finset.sum_le_sum fun j _ => by linarith [(hS' j).2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    have e : (Fintype.card J : ℝ) * η = η * k := mul_comm _ _
    rw [e] at this; linarith
  refine ⟨hΛ, fun hg hset => ?_⟩
  have hΛS := one_le_Lam S
  set ε : ℝ := 1 / D.c0 with hε
  have hε0 : 0 < ε := by positivity
  have hεc : ε * D.c0 = 1 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hc0
  have hginv : (gg S)⁻¹ * Λ₀ ≤ ε := by
    rw [inv_mul_le_iff₀ (gg_pos S)]
    calc Λ₀ = ε * (D.c0 * Λ₀) := by rw [← mul_assoc, hεc, one_mul]
      _ ≤ ε * gg S := by gcongr
      _ = _ := mul_comm _ _
  have hg0 := (ginv_mem S).1
  have hginv1 : (gg S)⁻¹ ≤ ε := (le_mul_of_one_le_right hg0.le hΛ1).trans hginv
  have hmj : ∀ j, (m j : ℝ) + 1 ≤ Λ₀ := fun j => by
    have := Finset.single_le_sum (f := fun j => (m j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)
    rw [hΛ₀]; linarith
  -- the pointers
  have hB := one_le_B hT S
  have hBu : D.B S ≤ D.c1 * Λ₀ ^ D.p := by
    change D.c1 * Lam S ^ D.p ≤ _; gcongr
  have hLB : 2 * Lc D.c0 S / D.B S ≤ ε := by
    have hr := hT.ratio S (q := 0) (by omega)
    rw [pow_zero, one_mul] at hr
    rw [div_le_iff₀ (by linarith)]
    have hL0 : 0 ≤ Lc D.c0 S := by rw [Lc_eq]; positivity
    have a1 : 2 * (D.c0 : ℝ) ^ 2 * Lc D.c0 S ≤ D.c0 * D.B S :=
      (mul_le_mul_of_nonneg_right hc1 hL0).trans hr
    have a2 : (D.c0 : ℝ) * (2 * Lc D.c0 S) ≤ D.c0 * (ε * D.B S) := by
      have h3 : ε * (2 * (D.c0 : ℝ) ^ 2 * Lc D.c0 S) ≤ ε * (D.c0 * D.B S) := by gcongr
      calc _ = (ε * D.c0) * (2 * D.c0 * Lc D.c0 S) := by rw [hεc]; ring
        _ = ε * (2 * (D.c0 : ℝ) ^ 2 * Lc D.c0 S) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left a2 (by linarith)
  have hzs : ∀ j, |‖D.zs j S‖ - 1| ≤ 4 * ε := by
    intro j
    have k1 := norm_zst_sub_le (p := D.p) h0 h1 j S (m j) (by
      rw [abs_sub_comm]; exact (hS j).trans (by linarith))
    have e1 : D.B S = Bc D.c1 D.p S := rfl
    have k2 : D.B S * |(m j : ℝ) - lam j S| ≤ ε := by
      rw [abs_sub_comm]
      calc D.B S * |lam j S - m j| ≤ D.c1 * Λ₀ ^ D.p * η := by gcongr; exact hS j
        _ = ε * (η * c) := by
            rw [hc]
            calc _ = (ε * D.c0) * (D.c1 * Λ₀ ^ D.p * η) := by rw [hεc, one_mul]
              _ = _ := by ring
        _ ≤ ε * 1 := by gcongr
        _ = ε := mul_one _
    have k3 : ‖D.zs j S - zeta S * vc D.c0 S ^ m j‖ ≤ 2 * ε := by
      rw [← e1] at k1; exact k1.trans (by linarith)
    have k4 := resonant_ge h0 S (m j)
    have k5 : ‖zeta S * vc D.c0 S ^ m j‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      have hv := norm_vc_le h0 S
      have hq := qc_mem h0 S
      exact mul_le_one₀ (norm_zeta_le S) (by positivity)
        (pow_le_one₀ (norm_nonneg _) (by linarith))
    have k6 : (m j : ℝ) * (Lc D.c0 S)⁻¹ ≤ ε := by
      have hL : 0 < Lc D.c0 S := by rw [Lc_eq]; positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hL, Lc_eq, ← mul_assoc, hεc, one_mul]
      have := Finset.single_le_sum (f := fun j => lam j S) (fun j _ => lam_nonneg j S)
        (Finset.mem_univ j)
      rw [Lam_eq]; linarith [(hS' j).1]
    have k7 : ((m j : ℝ) + 1) * (gg S)⁻¹ ≤ ε := by
      calc _ ≤ Λ₀ * (gg S)⁻¹ := by gcongr; exact hmj j
        _ = (gg S)⁻¹ * Λ₀ := mul_comm _ _
        _ ≤ ε := hginv
    have k8 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans k3)
    rw [abs_le]; constructor <;> linarith
  have hQj : ∀ j, 100 * D.Q (.inr j) S ^ 2 ≤ 12100 * ε ^ 2 := by
    intro j
    have h2 : D.Q (.inr j) S = (‖zc j S‖ - 1) * (‖zc j S‖ + 1) := by
      have : ‖zc j S‖ ^ 2 = D.Q (.inr j) S + 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zc, Par.Q]; ring
      linear_combination -this
    have h3 := (abs_norm_sub_norm_le _ _).trans (hset.z j)
    have h4 : |‖zc j S‖ - 1| ≤ 5 * ε := by
      have a := abs_le.1 h3; have b := abs_le.1 (hzs j)
      rw [abs_le]; constructor <;> linarith
    have h5 : |D.Q (.inr j) S| ≤ 11 * ε := by
      rw [h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖zc j S‖ + 1)]
      calc _ ≤ 5 * ε * (22 / 10) := by gcongr; linarith [(abs_le.1 h4).2]
        _ = _ := by ring
    calc 100 * D.Q (.inr j) S ^ 2 = 100 * |D.Q (.inr j) S| ^ 2 := by rw [sq_abs]
      _ ≤ 100 * (11 * ε) ^ 2 := by gcongr
      _ = _ := by ring
  have hQsum : ∑ j, 100 * D.Q (.inr j) S ^ 2 ≤ 121 / 10000 := by
    calc _ ≤ ∑ _j : J, 12100 * ε ^ 2 := Finset.sum_le_sum fun j _ => hQj j
      _ = 12100 * (k * ε) * ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ 12100 * (1 / 1000) * (1 / 1000) := by
          gcongr
          have : 1000 * k * ε ≤ D.c0 * ε := by gcongr
          linarith
      _ = _ := by norm_num
  have hQ0 : 100 * D.Q (.inl 0) S ^ 2 ≤ 1 / 100 := by
    have k1 := hlip Λ₀ η (fun j => lam j S) (fun j => (m j : ℝ)) hΛ1
      (fun j => by rw [abs_of_nonneg (lam_nonneg j S)]; linarith [hmj j, (hS' j).2])
      (fun j => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hmj j]) hS hη0.le
    rw [aeval_cast, hP, Int.cast_zero, sub_zero] at k1
    have k2 : |D.Q (.inl 0) S| ≤ 1 / 100 := by
      refine k1.trans ?_
      have : C * Λ₀ ^ q * η = η * d / 100 := by rw [hd]; ring
      rw [this]; linarith
    rw [← sq_abs]
    calc 100 * |D.Q (.inl 0) S| ^ 2 ≤ 100 * (1 / 100) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hQ1 : 100 * D.Q (.inl 1) S ^ 2 ≤ 1 / 100 := by
    have k2 : |D.Q (.inl 1) S| ≤ 1 / 100 := by
      refine arith_out (M := 1 + lam D.j0 S) hn hσ ?_ hset.u
      have : (n : ℝ) = m D.j0 + 1 := by rw [← hm]; push_cast; ring
      rw [show 1 + lam D.j0 S - (n : ℝ) = lam D.j0 S - m D.j0 by rw [this]; ring]
      refine (hS D.j0).trans ?_
      rw [le_div_iff₀ (by positivity)]; exact s3
    rw [← sq_abs]
    calc 100 * |D.Q (.inl 1) S| ^ 2 ≤ 100 * (1 / 100) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hf : 94 / 100 ≤ D.f S := by
    have k1 := prod_inv_ge Finset.univ (a := fun i => 100 * D.Q i S ^ 2) (fun i => by positivity)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at k1
    have k2 : 95 / 100 ≤ ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ := by linarith
    unfold Par.f
    calc (94 / 100 : ℝ) ≤ (999 / 1000) * (95 / 100) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) k2 (by norm_num) (by linarith)
  exact Rf_ge hf (f_mem D S).2 hset.y

end NoiseWindows
