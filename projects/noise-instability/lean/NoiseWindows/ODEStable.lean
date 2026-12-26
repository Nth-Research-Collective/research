import NoiseWindows.ODE

/-! # Local stability of the origin without noise -/

noncomputable section

namespace NoiseWindows

open Complex St Set Filter Topology

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

lemma stab_z (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) (j : J) {S : St J} {M : ℝ} (hr1 : rr S - 1 ≤ 1)
    (hM : D.rate S ≤ M) : gen D.drift 0 (fun S => S (iz j 0) ^ 2 + S (iz j 1) ^ 2) S
      ≤ -(S (iz j 0) ^ 2 + S (iz j 1) ^ 2) + 4 * D.c0 ^ 2 * M * (rr S - 1) := by
  refine (flow_z h0 h1 j S).trans ?_
  have hr := one_le_rr S
  have hγ := norm_gam_small h0 S
  have hR1 : 1 ≤ D.rate S := (one_le_pow₀ (one_le_rr _)).trans (le_rate D h0 _)
  rw [← norm_zc_sq]
  set n := ‖zc j S‖
  set G := ‖gam D.c0 S‖
  have hG0 : 0 ≤ G := norm_nonneg _
  have hG2 : G ^ 2 ≤ 4 * D.c0 ^ 2 * (rr S - 1) := by
    have h3 : 0 ≤ rr S - 1 := by linarith
    have a : G ≤ D.c0 * 2 * (rr S - 1) := by
      refine hγ.trans ?_
      gcongr; linarith
    calc G ^ 2 ≤ (D.c0 * 2 * (rr S - 1)) ^ 2 := by gcongr
      _ = 4 * D.c0 ^ 2 * (rr S - 1) * (rr S - 1) := by ring
      _ ≤ 4 * D.c0 ^ 2 * (rr S - 1) * 1 := by gcongr
      _ = _ := by ring
  have a1 : 2 * D.rate S * (n * G - n ^ 2) ≤ D.rate S * (G ^ 2 - n ^ 2) := by
    nlinarith [sq_nonneg (n - G)]
  have a2 : D.rate S * G ^ 2 ≤ M * (4 * D.c0 ^ 2 * (rr S - 1)) :=
    mul_le_mul hM hG2 (sq_nonneg _) (by linarith)
  have a3 : n ^ 2 ≤ D.rate S * n ^ 2 := le_mul_of_one_le_left (sq_nonneg n) hR1
  linarith

lemma stab_u {S : St J} {M : ℝ} (hZ : S iZ ^ 2 ≤ 1) (hM : D.K S * (4 * D.Ga S ^ 2) ≤ M) :
    2 * S iu * D.drift S iu ≤ -S iu ^ 2 + M * S iZ ^ 2 := by
  rw [drift_iu]
  have hK := one_le_K (D := D) S
  have hZ0 := sq_nonneg (S iZ)
  have a1 : 2 * S iu * (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu))
      ≤ D.K S * ((2 * D.Ga S * S iZ ^ 2) ^ 2 - S iu ^ 2) := by
    have := mul_nonneg (by linarith : 0 ≤ D.K S) (sq_nonneg (S iu - 2 * D.Ga S * S iZ ^ 2))
    linarith
  have h4 : 0 ≤ D.K S * (4 * D.Ga S ^ 2) := by positivity
  have a2 : D.K S * (2 * D.Ga S * S iZ ^ 2) ^ 2 ≤ M * S iZ ^ 2 := by
    calc _ = D.K S * (4 * D.Ga S ^ 2) * (S iZ ^ 2 * S iZ ^ 2) := by ring
      _ ≤ M * (S iZ ^ 2 * 1) := by gcongr; linarith
      _ = _ := by ring
  have a3 : S iu ^ 2 ≤ D.K S * S iu ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  linarith

lemma stab_y {S : St J} {M : ℝ} (hM : D.Y S * D.H0 S ≤ M) :
    2 * S iy * D.drift S iy ≤ -S iy ^ 2 + M * (rr S - 1) := by
  rw [flow_y]
  have hYH := one_le_YH (D := D) S
  have hf := f_mem D S
  have hf2 := f_le (D := D) S
  set c := D.Y S * D.H0 S
  have a1 : 2 * S iy * (c * (D.f S - S iy)) ≤ c * (D.f S ^ 2 - S iy ^ 2) := by
    have := mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg (S iy - D.f S))
    linarith
  have a2 : c * D.f S ^ 2 ≤ M * (rr S - 1) := by
    have : D.f S ^ 2 ≤ rr S - 1 := by nlinarith
    gcongr; linarith
  have a3 : S iy ^ 2 ≤ c * S iy ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hYH
  linarith

set_option maxHeartbeats 1000000 in
/-- **Local stability** of the origin. -/
theorem ode_stable (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (I : Set ℝ) (S : ℝ → St J), Start I → Sol D.drift I S → ‖S 0‖ < δ →
      ∀ t ∈ I, ‖S t‖ < ε := by
  have hc0 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  -- bounds of the coefficients in the unit ball
  have hcont : Continuous fun S : St J => D.rate S + D.Y S * D.H0 S + D.K S * (4 * D.Ga S ^ 2) := by
    have c1 := (PB_rate D).1.continuous
    have cr := (PB_rr (J := J)).1.continuous
    have c2 : Continuous fun S : St J => D.Y S * D.H0 S := by
      unfold Par.Y Par.H0
      exact (cr.pow _).mul (((PB_gg (J := J)).1.continuous.pow _).mul (continuous_finset_prod _
        fun i _ => continuous_const.add (continuous_const.mul ((tame_Q D i).1.continuous.pow 2))))
    have c3 : Continuous fun S : St J => D.K S * (4 * D.Ga S ^ 2) := by
      unfold Par.K Par.Ga; fun_prop
    exact (c1.add c2).add c3
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : St J) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  have posR : ∀ S : St J, 1 ≤ D.rate S := fun S => (one_le_pow₀ (one_le_rr _)).trans (le_rate D h0 _)
  have hM' : ∀ S : St J, ‖S‖ ≤ 1 → D.rate S ≤ M ∧ D.Y S * D.H0 S ≤ M ∧ D.K S * (4 * D.Ga S ^ 2) ≤ M := by
    intro S hS
    have h := hM S (by simpa using hS)
    have p1 := posR S; have p2 := one_le_YH (D := D) S; have p3 := one_le_K (D := D) S
    have p4 : 0 ≤ D.K S * (4 * D.Ga S ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
    exact ⟨by linarith, by linarith, by linarith⟩
  have hM1 : 1 ≤ M := (posR 0).trans (hM' 0 (by simp)).1
  set k : ℝ := (Fintype.card J : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set A := k * (4 * D.c0 ^ 2 * M) + M + 1 with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ k * (4 * (D.c0:ℝ) ^ 2 * M) := by positivity
                         linarith
  -- the Lyapunov function
  set zz : J → St J → ℝ := fun j S => S (iz j 0) ^ 2 + S (iz j 1) ^ 2 with hzz
  have dzz : ∀ j, ContDiff ℝ 2 (zz j) := fun j =>
    ((contDiff_coord _).pow 2).add ((contDiff_coord _).pow 2)
  set V : St J → ℝ := fun S => ((A • (rr S + (-1)) + ∑ j, zz j S) + A • S iZ ^ 2)
    + (S iu ^ 2 + S iy ^ 2) with hV
  have d1 : ContDiff ℝ 2 fun S : St J => A • (rr S + (-1)) :=
    ((PB_rr (J := J)).1.add contDiff_const).const_smul A
  have d2 : ContDiff ℝ 2 fun S : St J => ∑ j, zz j S := ContDiff.sum fun j _ => dzz j
  have d3 : ContDiff ℝ 2 fun S : St J => A • S iZ ^ 2 := ((contDiff_coord _).pow 2).const_smul A
  have d4 : ContDiff ℝ 2 fun S : St J => S iu ^ 2 + S iy ^ 2 :=
    ((contDiff_coord _).pow 2).add ((contDiff_coord _).pow 2)
  have dV : ContDiff ℝ 2 V := ((d1.add d2).add d3).add d4
  have hlow : ∀ S, ‖S‖ ^ 2 ≤ V S := fun S => by
    have hr := one_le_rr S
    have b1 := mul_le_mul_of_nonneg_right hA1 (by linarith : 0 ≤ rr S - 1)
    have b2 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg (S iZ))
    rw [norm_sq_split]; simp only [hV, hzz, smul_eq_mul, norm_zc_sq]; linarith
  have hupp : ∀ S, V S ≤ A * ‖S‖ ^ 2 := fun S => by
    have b1 : 0 ≤ ∑ j, zz j S := Finset.sum_nonneg fun j _ => by simp only [hzz]; positivity
    have b2 := mul_le_mul_of_nonneg_right hA1 b1
    have b3 := mul_le_mul_of_nonneg_right hA1 (by positivity : 0 ≤ S iu ^ 2 + S iy ^ 2)
    rw [norm_sq_split]; simp only [hV, smul_eq_mul, norm_zc_sq]
    simp only [hzz] at b1 b2 ⊢; linarith
  have key : ∀ S, V S ≤ 1 / 16 → gen D.drift 0 V S ≤ -V S := by
    intro S hVS
    have hn : ‖S‖ ^ 2 ≤ 1 / 16 := (hlow S).trans hVS
    have hn1 : ‖S‖ ≤ 1 := by nlinarith [norm_nonneg S]
    obtain ⟨m1, m2, m3⟩ := hM' S hn1
    have hr := one_le_rr S
    have hsp := norm_sq_split S
    have hzz0 : 0 ≤ ∑ j, ‖zc j S‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hr1 : rr S - 1 ≤ 1 / 16 := by nlinarith [sq_nonneg (S iZ), sq_nonneg (S iu), sq_nonneg (S iy)]
    have hZ1 : S iZ ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (S iu), sq_nonneg (S iy)]
    have hy1 : S iy ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (S iu), sq_nonneg (S iZ)]
    have hy2 : S iy ≤ 1 / 4 := by nlinarith
    have hR : Rf (S iy) ≤ -1 := by unfold Rf; nlinarith
    have e : gen D.drift 0 V S = A * (2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1)) + ∑ j, gen D.drift 0 (zz j) S
        + A * (2 * S iZ * D.drift S iZ) + (2 * S iu * D.drift S iu + 2 * S iy * D.drift S iy) := by
      rw [hV, gen_add ((d1.add d2).add d3) d4, gen_add (d1.add d2) d3, gen_add d1 d2,
        gen_const_smul ((PB_rr (J := J)).1.add contDiff_const), gen_const_smul ((contDiff_coord _).pow 2),
        gen_add (PB_rr (J := J)).1 contDiff_const, gen_const, flow_r, gen_sum Finset.univ dzz,
        gen_add ((contDiff_coord _).pow 2) ((contDiff_coord _).pow 2), gen_sq, gen_sq, gen_sq]
      simp only [smul_eq_mul]; ring
    have w1 : A * (2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1)) ≤ -2 * A * (rr S - 1) := by
      have h5 : rr S ^ D.l * Rf (S iy) * (rr S - 1) ≤ -1 * (rr S - 1) := by
        have hrl := one_le_rl (D := D) S
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ A)
      linarith
    have w2 : ∀ j, gen D.drift 0 (zz j) S ≤ -zz j S + 4 * D.c0 ^ 2 * M * (rr S - 1) := fun j =>
      stab_z h0 h1 j (by linarith) m1
    have w2' : ∑ j, gen D.drift 0 (zz j) S
        ≤ -∑ j, zz j S + k * (4 * D.c0 ^ 2 * M) * (rr S - 1) := by
      refine (Finset.sum_le_sum fun j _ => w2 j).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]; ring
    have w3 : A * (2 * S iZ * D.drift S iZ) ≤ -2 * A * S iZ ^ 2 := by
      rw [drift_iZ]
      have := one_le_Ga' (D := D) S
      have h5 : 0 ≤ A * S iZ ^ 2 := by positivity
      have h6 := mul_le_mul_of_nonneg_right this h5
      linarith
    have w4 : 2 * S iu * D.drift S iu ≤ -S iu ^ 2 + M * S iZ ^ 2 := stab_u (by linarith) m3
    have w5 : 2 * S iy * D.drift S iy ≤ -S iy ^ 2 + M * (rr S - 1) := stab_y m2
    rw [e]
    have e2 : V S = A * (rr S - 1) + ∑ j, zz j S + A * S iZ ^ 2 + (S iu ^ 2 + S iy ^ 2) := by
      simp only [hV, smul_eq_mul]; ring
    have w6 : k * (4 * D.c0 ^ 2 * M) * (rr S - 1) + M * (rr S - 1) ≤ A * (rr S - 1) := by
      rw [← add_mul]; gcongr; linarith
    have w7 : M * S iZ ^ 2 ≤ A * S iZ ^ 2 := by
      gcongr; have : 0 ≤ k * (4 * (D.c0:ℝ) ^ 2 * M) := by positivity
      linarith
    rw [e2]; linarith
  set η := min (1 / 16) (ε ^ 2 / 2) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨√(η / A), by positivity, fun I S hI hS hS0 t ht => ?_⟩
  obtain ⟨c, d⟩ := hS.comp dV
  have hV0 : V (S 0) ≤ η := by
    have h2 : ‖S 0‖ ^ 2 ≤ η / A := by
      have := Real.sq_sqrt (by positivity : 0 ≤ η / A)
      rw [← this]; gcongr
    calc V (S 0) ≤ A * ‖S 0‖ ^ 2 := hupp _
      _ ≤ A * (η / A) := by gcongr
      _ = η := by field_simp
  have := barrier hI le_rfl c d (fun t => hasDerivAt_const t η) hV0 (fun t _ _ he => by
    have := key (S t) (by rw [he]; exact min_le_left _ _)
    rw [he] at this; linarith) t ht (hI.1 ht)
  have h2 : ‖S t‖ ^ 2 ≤ ε ^ 2 / 2 := (hlow _).trans (this.trans (min_le_right _ _))
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith)

end NoiseWindows
