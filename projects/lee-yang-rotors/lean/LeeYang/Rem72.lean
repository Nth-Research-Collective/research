import LeeYang.LemTube

/-! Remark 7.2: isotropic couplings do not preserve all transforms without zeros in `Ω`. -/

open MvPolynomial Finset

namespace LeeYang

variable {D : ℕ}

theorem crossLap_one : Challenge.crossLap ((1 + ∑ i, X (Sum.inl i) ^ 2) * (1 + ∑ i, X (Sum.inr i) ^ 2) :
    MvPolynomial (Fin D ⊕ Fin D) ℂ) = 4 * ∑ i, X (Sum.inl i) * X (Sum.inr i) := by
  classical
  rw [Challenge.crossLap, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h2 : pderiv (Sum.inl i) (2 : MvPolynomial (Fin D ⊕ Fin D) ℂ) = 0 := by
    rw [show (2 : MvPolynomial (Fin D ⊕ Fin D) ℂ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  simp [pderiv_X, Pi.single_apply, h2]
  ring

theorem crossLap_two : Challenge.crossLap (4 * ∑ i, X (Sum.inl i) * X (Sum.inr i) :
    MvPolynomial (Fin D ⊕ Fin D) ℂ) = C (4 * (D : ℂ)) := by
  classical
  have h : ∀ i : Fin D, pderiv (Sum.inl i) (pderiv (Sum.inr i) (4 * ∑ i, X (Sum.inl i) * X (Sum.inr i) :
      MvPolynomial (Fin D ⊕ Fin D) ℂ)) = 4 := fun i => by
    rw [show (4 : MvPolynomial (Fin D ⊕ Fin D) ℂ) = C 4 from (map_ofNat C 4).symm, ← smul_eq_C_mul]
    simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]
  rw [Challenge.crossLap, sum_congr rfl fun i _ => h i, show (4 : MvPolynomial (Fin D ⊕ Fin D) ℂ) = C 4 from (map_ofNat C 4).symm]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, C_mul, mul_comm, map_natCast]

theorem crossLap_const (c : ℂ) : Challenge.crossLap (C c : MvPolynomial (Fin D ⊕ Fin D) ℂ) = 0 := by
  simp [Challenge.crossLap]

theorem rem_7_2 : Challenge.Rem_7_2 := by
  intro m F W
  have h1 : Challenge.crossLap F = _ := crossLap_one
  have h0 : ∀ k, Challenge.crossLap^[k + 3] F = 0 := by
    intro k
    rw [Function.iterate_add_apply]
    have : Challenge.crossLap^[3] F = 0 := by
      show Challenge.crossLap (Challenge.crossLap (Challenge.crossLap F)) = 0
      rw [h1, crossLap_two, crossLap_const]
    rw [this]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [Challenge.crossLap]
  have hW : ∀ (J : ℝ) (z : ℂ), W J z = z ^ 4 + (2 + 4 * J) * z ^ 2 + 1 + 2 * (m + 2) * J ^ 2 := by
    intro J z
    show ∑' k : ℕ, _ = _
    rw [tsum_eq_sum (s := range 3) fun k hk => ?_, sum_range_succ, sum_range_succ, sum_range_one]
    · rw [show Challenge.crossLap^[2] F = Challenge.crossLap (Challenge.crossLap F) from rfl,
        show Challenge.crossLap^[1] F = Challenge.crossLap F from rfl, h1, crossLap_two]
      simp [F, Nat.factorial]
      ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by simpa using hk)
      rw [h0, map_zero, mul_zero]
  have hd : ∀ J : ℝ, discrim 1 (2 + 4 * J) (1 + 2 * (m + 2) * J ^ 2) = 8 * J * (2 - m * J) := fun J => by
    rw [discrim]; ring
  refine ⟨fun h hh h2 => (lem_2_1 m).2.2.1 h hh ⟨-1, by norm_num, by push_cast; linear_combination h2⟩, hW, hd, fun J hm hJ => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ0 : 0 < J := lt_trans (by positivity) hJ
  have hneg : discrim 1 (2 + 4 * J) (1 + 2 * (m + 2) * J ^ 2) < 0 := by
    rw [hd]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    rw [div_lt_iff₀ hm'] at hJ; linarith
  have hre : ∀ z : ℂ, W J z = 0 → z.re ≠ 0 := by
    intro z hz h
    rw [hW] at hz
    have h2 : z = z.im * Complex.I := by apply Complex.ext <;> simp [h]
    rw [h2] at hz
    have h3 : ((1 * (-z.im ^ 2 * -z.im ^ 2) + (2 + 4 * J) * (-z.im ^ 2) + (1 + 2 * (m + 2) * J ^ 2) : ℝ) : ℂ) = 0 := by
      rw [← hz]; push_cast
      linear_combination (-(z.im : ℂ) ^ 4 * (Complex.I ^ 2 - 1) - (2 + 4 * (J : ℂ)) * (z.im : ℂ) ^ 2) * Complex.I_sq
    have h4 := discrim_eq_sq_of_quadratic_eq_zero (Complex.ofReal_eq_zero.1 h3)
    rw [h4] at hneg
    exact absurd hneg (not_lt.2 (sq_nonneg _))
  refine ⟨hneg, hre, ?_⟩
  obtain ⟨w, hw⟩ := exists_quadratic_eq_zero (K := ℂ) (a := 1) (b := 2 + 4 * J) (c := 1 + 2 * (m + 2) * J ^ 2) one_ne_zero
    (by obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (1 : ℂ) (2 + 4 * J) (1 + 2 * (m + 2) * J ^ 2)) two_pos
        exact ⟨r, by rw [← hr]; ring⟩)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have h5 : W J z = 0 := by rw [hW, ← hw, ← hz]; ring
  have h6 : W J (-z) = 0 := by rw [hW] at h5 ⊢; rw [← h5]; ring
  rcases lt_or_gt_of_ne (hre z h5) with h | h
  · exact ⟨-z, by simpa using h, h6⟩
  · exact ⟨z, h, h5⟩

end LeeYang
