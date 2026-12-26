import NoiseWindows.Coord

/-! # The variance filter: `w_u = δ⁻¹ (u + K Z² - σ²)` -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The rate of the variance filter as a function of the exponent alone. -/
def Kn (n : ℕ) (S : St J) : ℝ := 10 * rr S ^ n

omit [DecidableEq J] in
lemma PB_Kn (n : ℕ) : PB rr (Kn (J := J) n) := (PB.const _).mul one_le_rr (PB_rr.pow one_le_rr n)

lemma XF_Kn (n : ℕ) : XF (Kn (J := J) n) := fun S S' h => by unfold Kn; rw [XF_rr S S' h]

/-- The deviation of `u + K Z²` from the variance `s`, in units of `δ`. -/
def Par.wu (D : Par J) (s δ : ℝ) (S : St J) : ℝ := δ⁻¹ * (S iu + D.K S * S iZ ^ 2 - s)

/-- `2 K Γ Z²` in the drift of `u` cancels the drift of `K Z²`; Itô's term `K s` remains. -/
lemma gen_sensor (D : Par J) (s : ℝ) (S : St J) :
    gen D.drift s (fun S => S iu + D.K S * S iZ ^ 2 - s) S
      = -D.K S * (S iu + D.K S * S iZ ^ 2 - s) + D.K S ^ 2 * S iZ ^ 2
        + S iZ ^ 2 * gen D.drift s (Kn D.N2) S := by
  have hK : ContDiff ℝ 2 (Kn (J := J) D.N2) := (PB_Kn D.N2).1
  have hZ : ContDiff ℝ 2 fun S : St J => S iZ ^ 2 := (contDiff_coord _).pow 2
  have e1 : (fun S : St J => S iu + D.K S * S iZ ^ 2 - s)
      = fun S => S iu + (Kn D.N2 S * S iZ ^ 2 + (-s)) := by
    funext S; rw [Par.K, Kn]; ring
  have hcross : ∑ i, pd i (Kn D.N2) S * pd i (fun S : St J => S iZ ^ 2) S = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with i | i
    · have : pd (.inl i) (fun S : St J => S iZ ^ 2) S = 0 := by
        have h : fderiv ℝ (fun S : St J => S iZ ^ 2) S = (2 * S iZ) • pr iZ := by
          have := ((pr (J := J) iZ).hasFDerivAt (x := S)).pow 2
          simpa using this.fderiv
        rw [pd, h]; simp [e_apply, iZ]
      rw [this, mul_zero]
    · rw [(XF_Kn D.N2).pd_eq (diff_of hK), zero_mul]
  rw [e1, gen_add (contDiff_coord _) ((hK.mul hZ).add contDiff_const),
    gen_add (hK.mul hZ) contDiff_const, gen_const, gen_mul hK hZ, hcross, gen_coord, gen_sq,
    drift_iu, drift_iZ]
  have : Kn D.N2 S = D.K S := rfl
  rw [this]; ring

set_option maxHeartbeats 800000 in
/-- **Variance estimate.** The exponent `e` depends only on `N₂`. -/
theorem pen_sensor (N2 : ℕ) (hN : 1 ≤ N2) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ D : Par J, D.N2 = N2 → D.l ≤ 1 → ∀ s δ : ℝ, 0 ≤ s → 0 < δ →
      ContDiff ℝ 2 (D.wu s δ) ∧ ∀ S,
        gen D.drift s (fun S => Gf (‖D.wu s δ S‖ ^ 2)) S
          ≤ -D.K S * (‖D.wu s δ S‖ ^ 2 * Gf1 (‖D.wu s δ S‖ ^ 2))
            + C * ((1 + s) * (δ⁻¹ + δ⁻¹ ^ 2)) ^ 2
              * ((rr S)⁻¹ + ty S ^ 4 + rr S ^ (4 * e) * (S iZ ^ 2) ^ 4) := by
  have hPB := PB_Kn (J := J) N2
  obtain ⟨C1, K1, hC1, H1⟩ := gen_XF (XF_Kn (J := J) N2) hPB
  obtain ⟨dK, C2, K2, hC2, H2⟩ := hPB
  set n : ℝ := ((Fintype.card (Idx J) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set E0 : ℝ := 100 + C1 + n * (3 + 3 * C2 ^ 2 + 1200) with hE0
  have hE0' : 0 ≤ E0 := by positivity
  refine ⟨630 * E0 ^ 2, 2 * N2 + K1 + 2 * K2, by positivity, fun D e2 hl s δ hs hδ => ?_⟩
  have dF : ContDiff ℝ 2 fun S : St J => S iu + D.K S * S iZ ^ 2 - s := by
    have hK : ContDiff ℝ 2 D.K := by have := (PB_Kn (J := J) D.N2).1; exact this
    exact ((contDiff_coord _).add (hK.mul ((contDiff_coord _).pow 2))).sub contDiff_const
  have dw : ContDiff ℝ 2 (D.wu s δ) := by
    have := dF.const_smul δ⁻¹; exact this
  refine ⟨dw, fun S => ?_⟩
  have hr := one_le_rr S
  have ht := ty_nonneg S
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  set e' := 2 * N2 + K1 + 2 * K2 with he'
  set ρ := rr S ^ e' with hρ
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hr
  have hKS : D.K S = 10 * rr S ^ N2 := by rw [Par.K, e2]
  have hKr : rr S ≤ D.K S := by
    have : rr S ≤ rr S ^ N2 := by
      calc rr S = rr S ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hr hN
    rw [hKS]; linarith [rr_pos S]
  have hA : 0 < D.K S := lt_of_lt_of_le (rr_pos S) hKr
  have hK2 : D.K S ^ 2 ≤ 100 * ρ := by
    have : rr S ^ (2 * N2) ≤ ρ := pow_le_pow_right₀ hr (by omega)
    rw [hKS, mul_pow, ← pow_mul, mul_comm N2]; linarith
  have hgK : ‖gen D.drift s (Kn N2) S‖ ≤ C1 * (1 + s) * ρ * (1 + ty S) := by
    have h := H1 D hl s hs S
    rw [fderiv_rot_real (diff_of dK) S (fun θ => by unfold Kn; rw [rr_rotC]), smul_zero,
      sub_zero] at h
    refine h.trans ?_
    gcongr; exact pow_le_pow_right₀ hr (by omega)
  set z := S iZ ^ 2 with hz
  have hz0 : 0 ≤ z := sq_nonneg _
  set err := D.K S ^ 2 * z + z * gen D.drift s (Kn N2) S with herr
  set F := S iu + D.K S * z - s with hF
  have hgen : gen D.drift s (D.wu s δ) S = -D.K S * D.wu s δ S + δ⁻¹ * err := by
    have h := gen_sensor D s S
    have h' := gen_const_smul (b := D.drift) (s := s) dF δ⁻¹ S
    have e : D.wu s δ = fun S => δ⁻¹ • (S iu + D.K S * S iZ ^ 2 - s) := rfl
    rw [e, h', h, e2]; simp only [smul_eq_mul, herr]; ring
  set d := (1 + s) * (δ⁻¹ + δ⁻¹ ^ 2) with hd
  have hd1 : δ⁻¹ * (1 + s) ≤ d := by rw [hd]; nlinarith [sq_nonneg δ⁻¹]
  have hd2 : δ⁻¹ ^ 2 * (1 + s) ≤ d := by rw [hd]; nlinarith
  have hd0 : 0 ≤ d := by positivity
  set T := 1 + ρ * z * (1 + ty S) + ρ * z ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hTz : ρ * z * (1 + ty S) ≤ T := by rw [hT]; nlinarith [mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg z)]
  have herrb : |err| ≤ (100 + C1) * (1 + s) * T := by
    have a1 : |D.K S ^ 2 * z| ≤ 100 * (1 + s) * (ρ * z * (1 + ty S)) := by
      rw [abs_of_nonneg (by positivity)]
      calc D.K S ^ 2 * z ≤ 100 * ρ * z := by gcongr
        _ = 100 * 1 * (ρ * z * 1) := by ring
        _ ≤ _ := by gcongr <;> linarith
    have a2 : |z * gen D.drift s (Kn N2) S| ≤ C1 * (1 + s) * (ρ * z * (1 + ty S)) := by
      rw [abs_mul, abs_of_nonneg hz0]
      calc z * |gen D.drift s (Kn N2) S| ≤ z * (C1 * (1 + s) * ρ * (1 + ty S)) := by
            gcongr; exact hgK
        _ = _ := by ring
    calc |err| ≤ _ := abs_add_le _ _
      _ ≤ (100 + C1) * (1 + s) * (ρ * z * (1 + ty S)) := by linarith
      _ ≤ _ := by gcongr
  have hgrad : s * ∑ i, ‖pd i (D.wu s δ) S‖ ^ 2 ≤ n * (3 + 3 * C2 ^ 2 + 1200) * d * T := by
    have hfd : ‖fderiv ℝ (D.wu s δ) S‖ ≤ δ⁻¹ * (1 + (z * (C2 * rr S ^ K2) + D.K S * (2 * |S iZ|))) := by
      have h1 : HasFDerivAt (D.wu s δ)
          (δ⁻¹ • (pr iu + (Kn D.N2 S • ((2 * S iZ) • pr iZ) + (S iZ ^ 2) • fderiv ℝ (Kn D.N2) S))) S := by
        have k1 := (pr (J := J) iu).hasFDerivAt (x := S)
        have k2 : HasFDerivAt (fun S : St J => S iZ ^ 2) ((2 * S iZ) • pr iZ) S := by
          have := ((pr (J := J) iZ).hasFDerivAt (x := S)).pow 2
          simpa using this
        have k3 := (diff_of (PB_Kn (J := J) D.N2).1 S).hasFDerivAt
        have k4 := ((k1.add (k3.mul k2)).sub_const s).const_smul δ⁻¹
        exact k4
      rw [h1.fderiv, norm_smul, Real.norm_of_nonneg hδi.le]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add (norm_pr_le _) ((norm_add_le _ _).trans ?_))
      rw [norm_smul, norm_smul, norm_smul, add_comm]
      refine add_le_add ?_ ?_
      · rw [Real.norm_of_nonneg hz0, e2]; gcongr; exact (H2 S).h1
      · have : Kn D.N2 S = D.K S := rfl
        rw [this, Real.norm_of_nonneg hA.le, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (norm_pr_le _)) hA.le
    have hsq : (1 + (z * (C2 * rr S ^ K2) + D.K S * (2 * |S iZ|))) ^ 2
        ≤ (3 + 3 * C2 ^ 2 + 1200) * T := by
      have b1 : (rr S ^ K2) ^ 2 ≤ ρ := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hr (by omega)
      have b2 : (z * (C2 * rr S ^ K2)) ^ 2 ≤ C2 ^ 2 * (ρ * z ^ 2) := by
        calc _ = C2 ^ 2 * ((rr S ^ K2) ^ 2 * z ^ 2) := by ring
          _ ≤ _ := by gcongr
      have b3 : (D.K S * (2 * |S iZ|)) ^ 2 ≤ 400 * (ρ * z * (1 + ty S)) := by
        calc _ = 4 * (D.K S ^ 2 * z) * 1 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ ≤ 4 * (100 * ρ * z) * (1 + ty S) := by gcongr; linarith
          _ = _ := by ring
      have c1 : (1 : ℝ) ≤ T := by
        have : 0 ≤ ρ * z * (1 + ty S) := by positivity
        have : 0 ≤ ρ * z ^ 2 := by positivity
        linarith
      have c2 : ρ * z ^ 2 ≤ T := by
        have : 0 ≤ ρ * z * (1 + ty S) := by positivity
        linarith
      have c3 : C2 ^ 2 * (ρ * z ^ 2) ≤ C2 ^ 2 * T := by gcongr
      have c4 := sq_three (z * (C2 * rr S ^ K2)) (D.K S * (2 * |S iZ|))
      have c5 : (3 + 3 * C2 ^ 2 + 1200) * T = 3 * T + 3 * (C2 ^ 2 * T) + 1200 * T := by ring
      rw [c5]; linarith
    calc s * ∑ i, ‖pd i (D.wu s δ) S‖ ^ 2 ≤ s * (n * ‖fderiv ℝ (D.wu s δ) S‖ ^ 2) := by
          gcongr; exact sum_pd_sq_le _ S
      _ ≤ (1 + s) * (n * (δ⁻¹ * (1 + (z * (C2 * rr S ^ K2) + D.K S * (2 * |S iZ|)))) ^ 2) := by
          gcongr; linarith
      _ = (δ⁻¹ ^ 2 * (1 + s)) * n * (1 + (z * (C2 * rr S ^ K2) + D.K S * (2 * |S iZ|))) ^ 2 := by ring
      _ ≤ d * n * ((3 + 3 * C2 ^ 2 + 1200) * T) := by gcongr
      _ = _ := by ring
  have hE1 : δ⁻¹ * |err| ≤ (100 + C1) * d * T := by
    calc δ⁻¹ * |err| ≤ δ⁻¹ * ((100 + C1) * (1 + s) * T) := by gcongr
      _ = (100 + C1) * (δ⁻¹ * (1 + s)) * T := by ring
      _ ≤ _ := by gcongr
  have hp1 : 0 ≤ (100 + C1) * d * T := by positivity
  have hp2 : 0 ≤ n * (3 + 3 * C2 ^ 2 + 1200) * d * T := by positivity
  have hEsum : d * E0 * T = (100 + C1) * d * T + n * (3 + 3 * C2 ^ 2 + 1200) * d * T := by
    rw [hE0]; ring
  have F1 : inner ℝ (D.wu s δ S) (gen D.drift s (D.wu s δ) S)
      ≤ -D.K S * ‖D.wu s δ S‖ ^ 2 + (d * E0 * T) * ‖D.wu s δ S‖ := by
    have hi : inner ℝ (D.wu s δ S) (-D.K S * D.wu s δ S + δ⁻¹ * err)
        = -D.K S * |D.wu s δ S| ^ 2 + δ⁻¹ * err * D.wu s δ S := by
      rw [sq_abs, inner_real]; ring
    rw [hgen, hi, Real.norm_eq_abs]
    have : δ⁻¹ * err * D.wu s δ S ≤ (d * E0 * T) * |D.wu s δ S| := by
      calc _ ≤ |δ⁻¹ * err * D.wu s δ S| := le_abs_self _
        _ = δ⁻¹ * |err| * |D.wu s δ S| := by rw [abs_mul, abs_mul, abs_of_pos hδi]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have Fl := filter_lemma hs dw S hA F1 (hgrad.trans (by linarith))
  have hab := absorb_sensor (C := d * E0) (K := e') hr ht hz0 hKr
  refine Fl.trans (add_le_add le_rfl (hab.trans (le_of_eq ?_)))
  ring

end NoiseWindows
