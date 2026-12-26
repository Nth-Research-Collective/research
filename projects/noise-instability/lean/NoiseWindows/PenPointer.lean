import NoiseWindows.System
import NoiseWindows.Arith

/-! # The pointers: `w_j = c₀ (z_j - z*_j)` contracts at rate `ωκ` -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- `z_j` as a continuous linear map. -/
def zL (j : J) : St J →L[ℝ] ℂ :=
  ofRealCLM.comp (pr (iz j 0)) + I • (ofRealCLM.comp (pr (iz j 1)))

omit [DecidableEq J] in
lemma zL_apply (j : J) (S : St J) : zL j S = zc j S := by simp [zL, zc]

/-- The deviation of pointer `j` from its steady response. -/
def Par.wz (D : Par J) (j : J) (S : St J) : ℂ := (D.c0 : ℝ) • (zc j S - D.zs j S)

lemma contDiff_zc (j : J) : ContDiff ℝ 2 (zc (J := J) j) := by
  have : zc (J := J) j = fun S => zL j S := funext fun S => (zL_apply j S).symm
  rw [this]; exact (zL j).contDiff

lemma inner_mul_left_complex (c w : ℂ) : inner ℝ w (c * w) = c.re * ‖w‖ ^ 2 := by
  rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

/-- **Pointer estimate.** The exponent `K` depends only on `c₀, c₁, p`. -/
theorem pen_pointer (c0 c1 p : ℕ) (h0 : 2 ≤ c0) (h1 : 1 ≤ c1) (j : J) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ D : Par J, D.c0 = c0 → D.c1 = c1 → D.p = p → D.l ≤ 1 →
      2 * K + 1 ≤ D.N1 → ContDiff ℝ 2 (D.wz j) ∧ ∀ s : ℝ, 0 ≤ s → ∀ S,
        gen D.drift s (fun S => Gf (‖D.wz j S‖ ^ 2)) S
          ≤ -D.rate S * (‖D.wz j S‖ ^ 2 * Gf1 (‖D.wz j S‖ ^ 2))
            + C * (1 + s) ^ 2 * ((rr S)⁻¹ + ty S ^ 4 + (S iZ ^ 2) ^ 4) := by
  have h0' : (2 : ℝ) ≤ c0 := by exact_mod_cast h0
  have h1' : (1 : ℝ) ≤ c1 := by exact_mod_cast h1
  have hPB := (PB_zst (J := J) (c0 := c0) (c1 := c1) (p := p) h0' j).1
  obtain ⟨C1, K1, hC1, H1⟩ := gen_XF (XF_zst (J := J) c0 c1 p j) hPB
  obtain ⟨dz, C2, K2, hC2, H2⟩ := hPB
  set n : ℝ := ((Fintype.card (Idx J) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set E0 : ℝ := c0 * C1 + n * (c0 * (‖zL (J := J) j‖ + C2)) ^ 2 with hE0
  have hE0' : 0 ≤ E0 := by positivity
  refine ⟨378 * E0 ^ 2, K1 + 2 * K2, by positivity, fun D e0 e1 e2 hl hN => ?_⟩
  have hzs : ∀ S, D.zs j S = zst c0 c1 p j S := fun S => by unfold Par.zs; rw [e0, e1, e2]
  have hzs' : D.zs j = zst c0 c1 p j := funext hzs
  have dw : ContDiff ℝ 2 (D.wz j) := by
    unfold Par.wz; rw [hzs']; exact ((contDiff_zc j).sub dz).const_smul _
  refine ⟨dw, fun s hs S => ?_⟩
  have hr := one_le_rr S
  have ht := ty_nonneg S
  have hD0 : 2 ≤ D.c0 := e0 ▸ h0
  have hrate : rr S ^ D.N1 ≤ D.rate S := le_rate D hD0 S
  have hA : 0 < D.rate S := lt_of_lt_of_le (pow_pos (rr_pos S) _) hrate
  -- the generator of the deviation
  set rem : ℂ := gen D.drift s (zst c0 c1 p j) S - D.om S • fderiv ℝ (zst c0 c1 p j) S (rotV S)
    with hrem
  have hremb : ‖rem‖ ≤ C1 * (1 + s) * rr S ^ K1 * (1 + ty S) := H1 D hl s hs S
  have hBne : (D.B S : ℂ) ≠ 0 := by
    have : 1 ≤ D.B S := by
      have := one_le_Bc (p := D.p) (c1 := D.c1) (by rw [e1]; exact h1') S; exact this
    exact_mod_cast (by linarith : D.B S ≠ 0)
  have hgen : gen D.drift s (D.wz j) S
      = (D.om S * (I * (1 + lam j S) - (D.B S : ℂ)⁻¹)) * D.wz j S - (c0 : ℝ) • rem := by
    have e : D.wz j = fun S => (D.c0 : ℝ) • (zL j S + (-1 : ℝ) • zst c0 c1 p j S) := by
      funext S; rw [Par.wz, hzs, zL_apply]; simp [sub_eq_add_neg]
    rw [e, gen_const_smul ((zL j).contDiff.add (dz.const_smul _)),
      gen_add (zL j).contDiff (dz.const_smul _), gen_const_smul dz, gen_clm]
    have hz : zL j (D.drift S) = D.bz j S := by
      rw [zL_apply, zc, drift_iz0, drift_iz1, mul_comm I]; exact Complex.re_add_im _
    have hrot := zst_rot (c0 := (c0 : ℝ)) (c1 := (c1 : ℝ)) (p := p) h0' h1' j S
    have hg : gen D.drift s (zst (J := J) c0 c1 p j) S
        = rem + D.om S • fderiv ℝ (zst c0 c1 p j) S (rotV S) := by rw [hrem]; ring
    have hB' : D.B S = Bc c1 p S := by unfold Par.B; rw [e1, e2]
    rw [hz, hg, hrot, Par.bz, hB', e0]
    beta_reduce
    rw [zL_apply]
    simp only [Complex.real_smul]
    push_cast; ring
  have hombk : D.om S * (D.B S)⁻¹ = D.rate S := by
    have : D.B S ≠ 0 := by exact_mod_cast hBne
    unfold Par.om; field_simp
  -- hypotheses of the filter lemma
  set E : ℝ := (1 + s) * E0 * rr S ^ (K1 + 2 * K2) * (1 + ty S + 0) with hE
  have hK1 : rr S ^ K1 ≤ rr S ^ (K1 + 2 * K2) := pow_le_pow_right₀ hr (by omega)
  have hK2 : rr S ^ (2 * K2) ≤ rr S ^ (K1 + 2 * K2) := pow_le_pow_right₀ hr (by omega)
  have E1 : c0 * ‖rem‖ ≤ (1 + s) * (c0 * C1) * rr S ^ (K1 + 2 * K2) * (1 + ty S) := by
    calc c0 * ‖rem‖ ≤ c0 * (C1 * (1 + s) * rr S ^ (K1 + 2 * K2) * (1 + ty S)) := by
          gcongr; exact hremb.trans (by gcongr)
      _ = _ := by ring
  have E2 : s * ∑ i, ‖pd i (D.wz j) S‖ ^ 2
      ≤ (1 + s) * (n * (c0 * (‖zL (J := J) j‖ + C2)) ^ 2) * rr S ^ (K1 + 2 * K2) * (1 + ty S) := by
    have hf : ‖fderiv ℝ (D.wz j) S‖ ≤ c0 * (‖zL (J := J) j‖ + C2) * rr S ^ K2 := by
      have : fderiv ℝ (D.wz j) S = (c0 : ℝ) • (zL j - fderiv ℝ (zst c0 c1 p j) S) := by
        have e : D.wz j = fun S => (c0 : ℝ) • (zL j S - zst c0 c1 p j S) := by
          funext S; rw [Par.wz, hzs, zL_apply, e0]
        rw [e]
        exact (((zL j).hasFDerivAt.sub (diff_of dz S).hasFDerivAt).const_smul (c0 : ℝ)).fderiv
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      gcongr
      have h1r : 1 ≤ rr S ^ K2 := one_le_pow₀ hr
      calc ‖zL j - fderiv ℝ (zst c0 c1 p j) S‖
          ≤ ‖zL (J := J) j‖ + C2 * rr S ^ K2 := norm_sub_le_of_le le_rfl (H2 S).h1
        _ ≤ ‖zL (J := J) j‖ * rr S ^ K2 + C2 * rr S ^ K2 := by
            gcongr; exact le_mul_of_one_le_right (norm_nonneg _) h1r
        _ = _ := by ring
    calc s * ∑ i, ‖pd i (D.wz j) S‖ ^ 2 ≤ s * (n * ‖fderiv ℝ (D.wz j) S‖ ^ 2) := by
          gcongr; exact sum_pd_sq_le _ S
      _ ≤ (1 + s) * (n * (c0 * (‖zL (J := J) j‖ + C2) * rr S ^ K2) ^ 2) := by gcongr; linarith
      _ = (1 + s) * (n * (c0 * (‖zL (J := J) j‖ + C2)) ^ 2) * rr S ^ (2 * K2) * 1 := by
          rw [pow_mul']; ring
      _ ≤ _ := by gcongr; linarith
  have hEsum : E = (1 + s) * (c0 * C1) * rr S ^ (K1 + 2 * K2) * (1 + ty S)
      + (1 + s) * (n * (c0 * (‖zL (J := J) j‖ + C2)) ^ 2) * rr S ^ (K1 + 2 * K2) * (1 + ty S) := by
    rw [hE, hE0]; ring
  have hp1 : 0 ≤ (1 + s) * (c0 * C1) * rr S ^ (K1 + 2 * K2) * (1 + ty S) := by positivity
  have hp2 : 0 ≤ (1 + s) * (n * (c0 * (‖zL (J := J) j‖ + C2)) ^ 2) * rr S ^ (K1 + 2 * K2)
      * (1 + ty S) := by positivity
  have F1 : inner ℝ (D.wz j S) (gen D.drift s (D.wz j) S)
      ≤ -D.rate S * ‖D.wz j S‖ ^ 2 + E * ‖D.wz j S‖ := by
    rw [hgen, inner_sub_right, inner_mul_left_complex]
    have hre : ((D.om S : ℂ) * (I * (1 + lam j S) - (D.B S : ℂ)⁻¹)).re = -D.rate S := by
      rw [← hombk, ← Complex.ofReal_inv]
      simp
    rw [hre]
    have hi : -inner ℝ (D.wz j S) ((c0 : ℝ) • rem) ≤ ‖D.wz j S‖ * (c0 * ‖rem‖) := by
      have := abs_real_inner_le_norm (D.wz j S) ((c0 : ℝ) • rem)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this
      exact (neg_le_abs _).trans this
    have : ‖D.wz j S‖ * (c0 * ‖rem‖) ≤ ‖D.wz j S‖ * E := by
      gcongr; linarith
    linarith
  have F := filter_lemma hs dw S hA F1 (E2.trans (by linarith))
  have hab := absorb (C := (1 + s) * E0) (A := D.rate S) hr ht (le_refl (0:ℝ)) hrate hN
  have hZ : 0 ≤ (S iZ ^ 2) ^ 4 := by positivity
  refine F.trans ?_
  refine add_le_add le_rfl (hab.trans ?_)
  calc 378 * ((1 + s) * E0) ^ 2 * ((rr S)⁻¹ + ty S ^ 4 + 0 ^ 4)
      = 378 * E0 ^ 2 * (1 + s) ^ 2 * ((rr S)⁻¹ + ty S ^ 4 + 0) := by ring
    _ ≤ _ := by gcongr

end NoiseWindows
