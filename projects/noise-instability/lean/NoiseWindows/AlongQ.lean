import NoiseWindows.Target

/-! # The tested quantities along the drift -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The same system with a different last exponent. -/
def Par.setN (D : Par J) (n : ℕ) : Par J := { D with N4 := n }

lemma norm_gam_le {c0 : ℝ} (h0 : 2 ≤ c0) (S : St J) : ‖gam c0 S‖ ≤ Lc c0 S := by
  have hL := Lc_ge h0 S
  have h1 : 1 - ‖vc c0 S‖ ≤ ‖1 - vc c0 S‖ := by
    have := norm_sub_norm_le (1 : ℂ) (vc c0 S); simpa using this
  have h2 := norm_vc_le h0 S
  rw [qc_eq h0] at h2
  have h3 : (Lc c0 S)⁻¹ ≤ ‖1 - vc c0 S‖ := by linarith
  have h4 : ‖1 - vc c0 S‖⁻¹ ≤ Lc c0 S := by
    have := inv_anti₀ (inv_pos.2 (by linarith)) h3; rwa [inv_inv] at this
  rw [gam, norm_mul, norm_inv]
  calc ‖zeta S‖ * ‖1 - vc c0 S‖⁻¹ ≤ 1 * Lc c0 S := by gcongr; exact norm_zeta_le S
    _ = _ := one_mul _

lemma PB_rate (D : Par J) : PB rr D.rate := by
  have hre : PB rr (fun S : St J => (zeta S).re) := PB_zeta.clm one_le_rr reCLM
  have him : PB rr (fun S : St J => (zeta S).im) := PB_zeta.clm one_le_rr imCLM
  have hL := PB_Lc (J := J) (c0 := D.c0)
  have hL1 := hL.add one_le_rr (PB.const (-1 : ℝ))
  have h1 := ((hL.add one_le_rr ((PB.const (-1 : ℝ)).mul one_le_rr (hL1.mul one_le_rr hre))).pow
    one_le_rr 2).add one_le_rr ((hL1.mul one_le_rr him).pow one_le_rr 2)
  have h := ((PB_rr.pow one_le_rr D.N1).mul one_le_rr (PB_gg.pow one_le_rr D.E1)).mul one_le_rr h1
  rw [show D.rate = fun S => rr S ^ D.N1 * gg S ^ D.E1
      * ((Lc D.c0 S + (-1) * ((Lc D.c0 S + (-1)) * (zeta S).re)) ^ 2
        + ((Lc D.c0 S + (-1)) * (zeta S).im) ^ 2) from
    funext fun S => by unfold Par.rate Par.Dn; ring]
  exact h

/-- `Re (z̄ b_z) = ω κ (Re(z̄ γ) - |z|²)`. -/
lemma radial_z (D : Par J) (h1 : 1 ≤ D.c1) (j : J) (S : St J) :
    S (iz j 0) * (D.bz j S).re + S (iz j 1) * (D.bz j S).im
      = D.rate S * (inner ℝ (zc j S) (gam D.c0 S) - ‖zc j S‖ ^ 2) := by
  have hB : D.B S ≠ 0 := by
    have : (1 : ℝ) ≤ D.c1 := by exact_mod_cast h1
    have := one_le_Bc (p := D.p) this S
    unfold Par.B; linarith
  have hre : (zc j S).re = S (iz j 0) := by simp [zc]
  have him : (zc j S).im = S (iz j 1) := by simp [zc]
  rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← hre, ← him, Par.bz,
    Par.om, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  field_simp; ring

section
variable (D : Par J)

/-- The bound asked of the derivative of `Q` along the drift, uniformly in the last exponent. -/
def Along (Q : St J → ℝ) : Prop := ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ n S,
  |fderiv ℝ Q S ((D.setN n).drift S)| ≤ C * rr S ^ K * (1 + |Q S|) * (1 + ty S + S iZ ^ 2)

lemma along_XF (hl : D.l ≤ 1) {Q : St J → ℝ} (hQ : PB rr Q) (hX : XF Q)
    (hrot : ∀ S (θ : ℝ), Q (rotC S θ) = Q S) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ n S,
      |fderiv ℝ Q S ((D.setN n).drift S)| ≤ C * rr S ^ K * (1 + ty S) := by
  obtain ⟨d, C, K, hC, h⟩ := hQ
  refine ⟨41 * C, K + 2, by positivity, fun n S => ?_⟩
  refine (XF.along_const (D.setN n) hl hX (diff_of d) S
    (fderiv_rot_real (diff_of d) S (hrot S)) (h S).h1).trans (le_of_eq ?_)
  rw [pow_add]; ring

lemma along_Q0 (hl : D.l ≤ 1) : Along D (D.Q (.inl 0)) := by
  obtain ⟨C, K, hC, h⟩ := along_XF D hl (PB_Pl D.P) (XF_Pl D.P) (Pl_rotC D.P)
  refine ⟨C, K, hC, fun n S => ?_⟩
  rw [Q0_eq]
  have hr := one_le_rr S; have ht := ty_nonneg S
  refine (h n S).trans ?_
  have a1 : (1 : ℝ) ≤ 1 + |Pl D.P S| := by linarith [abs_nonneg (Pl D.P S)]
  calc C * rr S ^ K * (1 + ty S) = C * rr S ^ K * 1 * (1 + ty S + 0) := by ring
    _ ≤ _ := by gcongr; exact sq_nonneg _

lemma along_Q1 (hl : D.l ≤ 1) : Along D (D.Q (.inl 1)) := by
  have hXM : XF (Mj (J := J) D.j0) := fun S S' h => by unfold Mj; rw [XF_lam _ S S' h]
  have hrM : ∀ (S : St J) (θ : ℝ), Mj D.j0 (rotC S θ) = Mj D.j0 S := fun S θ => by
    unfold Mj; rw [lam_rotC]
  have hM := PB_Mj (J := J) D.j0
  have hM3 := hM.pow one_le_rr 3
  obtain ⟨C1, K1, hC1, H1⟩ := along_XF D hl hM hXM hrM
  obtain ⟨C3, K3, hC3, H3⟩ := along_XF D hl hM3 (fun S S' h => by rw [hXM S S' h])
    (fun S θ => by rw [hrM])
  obtain ⟨dM, C, K, hC, h⟩ := hM
  obtain ⟨dM3, C', K', hC', h'⟩ := hM3
  set c : ℝ := 1 + C + C' + C1 + C3 + 10 + (10 + 2 * D.N2) with hc
  set k : ℕ := K + K' + K1 + K3 + D.N2 + D.N3 with hk
  have hc0 : 0 ≤ c := by positivity
  refine ⟨20 * c ^ 3, 3 * k, by positivity, fun n S => ?_⟩
  have hr := one_le_rr S; have ht := ty_nonneg S
  set ρ := c * rr S ^ k with hρ
  have hN2 : (0:ℝ) ≤ D.N2 := Nat.cast_nonneg _
  have p : 1 ≤ rr S ^ k := one_le_pow₀ hr
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have hρ1 : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hc1 p
  have bM : Mj D.j0 S ≤ ρ := (le_abs_self _).trans
    ((h S).h0.trans (bump one_le_rr hC (by rw [hc]; linarith) (by omega) S))
  have bM3 : Mj D.j0 S ^ 3 ≤ ρ := (le_abs_self _).trans
    ((h' S).h0.trans (bump one_le_rr hC' (by rw [hc]; linarith) (by omega) S))
  have b1 : |fderiv ℝ (Mj D.j0) S ((D.setN n).drift S)| ≤ ρ * (1 + ty S) :=
    (H1 n S).trans (by gcongr; exact bump one_le_rr hC1 (by rw [hc]; linarith) (by omega) S)
  have b3 : |fderiv ℝ (fun S => Mj D.j0 S ^ 3) S ((D.setN n).drift S)| ≤ ρ * (1 + ty S) :=
    (H3 n S).trans (by gcongr; exact bump one_le_rr hC3 (by rw [hc]; linarith) (by omega) S)
  have bK : D.K S ≤ ρ := bump one_le_rr (by norm_num) (by rw [hc]; linarith) (by omega) S
  have bG : D.Ga S ≤ ρ := bump one_le_rr (by positivity) (by rw [hc]; linarith) (by omega) S
  have hMp := one_le_Mj D.j0 S
  have hM3p : 1 ≤ Mj D.j0 S ^ 3 := one_le_pow₀ hMp
  have hK0 : 0 ≤ D.K S := by have := rr_pos S; unfold Par.K; positivity
  have hG0 : 0 ≤ D.Ga S := by have := rr_pos S; unfold Par.Ga; positivity
  have eQ : D.Q (.inl 1) = fun S => Mj D.j0 S ^ 3 * S iu + (-1) * Mj D.j0 S := funext (Q1_eq D)
  set q := D.Q (.inl 1) S with hq
  have eq : Mj D.j0 S ^ 3 * S iu = q + Mj D.j0 S := by rw [hq, Q1_eq]; ring
  have hMu : Mj D.j0 S ^ 3 * |S iu| ≤ |q| + ρ := by
    calc Mj D.j0 S ^ 3 * |S iu| = |Mj D.j0 S ^ 3 * S iu| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < Mj D.j0 S ^ 3)]
      _ = |q + Mj D.j0 S| := by rw [eq]
      _ ≤ |q| + |Mj D.j0 S| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos (by linarith : 0 < Mj D.j0 S)]; gcongr
  have hu : |S iu| ≤ |q| + ρ := (le_mul_of_one_le_left (abs_nonneg _) hM3p).trans hMu
  have hfd : fderiv ℝ (D.Q (.inl 1)) S ((D.setN n).drift S)
      = Mj D.j0 S ^ 3 * (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu))
        + S iu * fderiv ℝ (fun S => Mj D.j0 S ^ 3) S ((D.setN n).drift S)
        - fderiv ℝ (Mj D.j0) S ((D.setN n).drift S) := by
    have k1 := (((diff_of dM3 S).hasFDerivAt).mul ((pr (J := J) iu).hasFDerivAt (x := S))).add
      ((diff_of dM S).hasFDerivAt.const_mul (-1))
    rw [eQ, HasFDerivAt.fderiv (f := fun S => Mj D.j0 S ^ 3 * S iu + (-1) * Mj D.j0 S) k1]
    have := drift_iu (D.setN n) S
    simp only [add_apply, smul_apply, pr_apply, smul_eq_mul, this]
    change Mj D.j0 S ^ 3 * (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu)) + _ + _ = _
    ring
  rw [hfd]
  have t1 : |Mj D.j0 S ^ 3 * (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu))|
      ≤ 2 * ρ ^ 3 * S iZ ^ 2 + ρ * (|q| + ρ) := by
    have e1 : |Mj D.j0 S ^ 3 * (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu))|
        = Mj D.j0 S ^ 3 * D.K S * |2 * D.Ga S * S iZ ^ 2 - S iu| := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Mj D.j0 S ^ 3), abs_of_nonneg hK0]; ring
    have e2 : |2 * D.Ga S * S iZ ^ 2 - S iu| ≤ 2 * D.Ga S * S iZ ^ 2 + |S iu| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * D.Ga S * S iZ ^ 2)]
    rw [e1]
    calc _ ≤ Mj D.j0 S ^ 3 * D.K S * (2 * D.Ga S * S iZ ^ 2 + |S iu|) := by gcongr
      _ = 2 * (Mj D.j0 S ^ 3 * D.K S * D.Ga S) * S iZ ^ 2
          + D.K S * (Mj D.j0 S ^ 3 * |S iu|) := by ring
      _ ≤ 2 * (ρ * ρ * ρ) * S iZ ^ 2 + ρ * (|q| + ρ) := by gcongr
      _ = _ := by ring
  have t2 : |S iu * fderiv ℝ (fun S => Mj D.j0 S ^ 3) S ((D.setN n).drift S)|
      ≤ (|q| + ρ) * (ρ * (1 + ty S)) := by rw [abs_mul]; gcongr
  have final : 2 * ρ ^ 3 * S iZ ^ 2 + ρ * (|q| + ρ) + (|q| + ρ) * (ρ * (1 + ty S)) + ρ * (1 + ty S)
      ≤ 20 * ρ ^ 3 * (1 + |q|) * (1 + ty S + S iZ ^ 2) := by
    have hq0 := abs_nonneg q
    have hz0 := sq_nonneg (S iZ)
    set a := |q|; set z := S iZ ^ 2; set t := ty S
    have r2 : ρ ≤ ρ ^ 3 := le_self_pow₀ hρ1 (by norm_num)
    have r3 : ρ ^ 2 ≤ ρ ^ 3 := pow_le_pow_right₀ hρ1 (by norm_num)
    have w1 : (1:ℝ) ≤ 1 + a := by linarith
    have w2 : 1 + t ≤ 1 + t + z := by linarith
    have w3 : z ≤ 1 + t + z := by linarith
    have hW : 0 ≤ ρ ^ 3 * (1 + a) * (1 + t + z) := by positivity
    have s1 : ρ ^ 3 * z ≤ ρ ^ 3 * (1 + a) * (1 + t + z) := by
      calc ρ ^ 3 * z = ρ ^ 3 * 1 * z := by ring
        _ ≤ _ := by gcongr
    have s2 : ρ * (a + ρ) ≤ ρ ^ 3 * (1 + a) * (1 + t + z) := by
      calc ρ * (a + ρ) = ρ * a + ρ ^ 2 := by ring
        _ ≤ ρ ^ 3 * a + ρ ^ 3 := by gcongr
        _ = ρ ^ 3 * (1 + a) * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    have s3 : (a + ρ) * (ρ * (1 + t)) ≤ ρ ^ 3 * (1 + a) * (1 + t + z) := by
      calc (a + ρ) * (ρ * (1 + t)) = (ρ * a + ρ ^ 2) * (1 + t) := by ring
        _ ≤ (ρ ^ 3 * a + ρ ^ 3) * (1 + t + z) := by gcongr
        _ = _ := by ring
    have s4 : ρ * (1 + t) ≤ ρ ^ 3 * (1 + a) * (1 + t + z) := by
      calc ρ * (1 + t) = ρ * 1 * (1 + t) := by ring
        _ ≤ _ := by gcongr
    linarith
  have e3 : ρ ^ 3 = c ^ 3 * rr S ^ (3 * k) := by rw [hρ, mul_pow, ← pow_mul, mul_comm k]
  calc _ ≤ _ := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add t1 t2) b1
    _ ≤ _ := final
    _ = _ := by rw [e3]; ring

lemma along_Qj (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) (j : J) : Along D (D.Q (.inr j)) := by
  have h0' : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  obtain ⟨-, C, K, hC, h⟩ := (PB_rate D).mul one_le_rr (PB_Lc (J := J) (c0 := D.c0))
  refine ⟨8 * C, K, by positivity, fun n S => ?_⟩
  have hr := one_le_rr S; have ht := ty_nonneg S
  have hL := Lc_ge h0' S
  have hR : 0 < D.rate S := lt_of_lt_of_le (pow_pos (rr_pos S) _) (le_rate D h0 S)
  have hRL : D.rate S * Lc D.c0 S ≤ C * rr S ^ K := (le_abs_self _).trans (h S).h0
  have eQ : D.Q (.inr j) = fun S => S (iz j 0) * S (iz j 0) + S (iz j 1) * S (iz j 1) + (-1) :=
    funext (Qj_eq D j)
  have hfd : fderiv ℝ (D.Q (.inr j)) S ((D.setN n).drift S)
      = 2 * (S (iz j 0) * (D.bz j S).re + S (iz j 1) * (D.bz j S).im) := by
    have p0 := (pr (J := J) (iz j 0)).hasFDerivAt (x := S)
    have p1 := (pr (J := J) (iz j 1)).hasFDerivAt (x := S)
    rw [eQ, HasFDerivAt.fderiv
      (f := fun S : St J => S (iz j 0) * S (iz j 0) + S (iz j 1) * S (iz j 1) + (-1))
      (((p0.mul p0).add (p1.mul p1)).add_const (-1))]
    have a0 := drift_iz0 (D.setN n) S j
    have a1 := drift_iz1 (D.setN n) S j
    simp only [add_apply, smul_apply, pr_apply, smul_eq_mul, a0, a1]
    change _ * (D.bz j S).re + _ * (D.bz j S).re + (_ * (D.bz j S).im + _ * (D.bz j S).im) = _
    ring
  rw [hfd, radial_z D h1]
  have hz : ‖zc j S‖ ^ 2 = D.Q (.inr j) S + 1 := by
    rw [Qj_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zc]
  set q := D.Q (.inr j) S
  have hq := le_abs_self q
  have hq0 := abs_nonneg q
  have hin : |inner ℝ (zc j S) (gam D.c0 S)| ≤ ‖zc j S‖ * Lc D.c0 S :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_gam_le h0' S)
  have hz1 : ‖zc j S‖ ≤ 1 + |q| := by nlinarith [sq_nonneg (‖zc j S‖ - 1), norm_nonneg (zc j S)]
  have m1 : |inner ℝ (zc j S) (gam D.c0 S) - ‖zc j S‖ ^ 2| ≤ 2 * Lc D.c0 S * (1 + |q|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg ‖zc j S‖), hz]
    have : ‖zc j S‖ * Lc D.c0 S ≤ (1 + |q|) * Lc D.c0 S := by gcongr
    nlinarith
  have hT : (1 : ℝ) ≤ 1 + ty S + S iZ ^ 2 := by linarith [sq_nonneg (S iZ)]
  rw [abs_mul, abs_mul, abs_two, abs_of_pos hR]
  calc 2 * (D.rate S * |inner ℝ (zc j S) (gam D.c0 S) - ‖zc j S‖ ^ 2|)
      ≤ 2 * (D.rate S * (2 * Lc D.c0 S * (1 + |q|))) := by gcongr
    _ = 4 * (D.rate S * Lc D.c0 S) * (1 + |q|) * 1 := by ring
    _ ≤ 4 * (C * rr S ^ K) * (1 + |q|) * (1 + ty S + S iZ ^ 2) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ C * rr S ^ K * (1 + |q|) * (1 + ty S + S iZ ^ 2) := by positivity
        linarith

lemma along_Q (hl : D.l ≤ 1) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) (i) : Along D (D.Q i) := by
  rcases i with i | j
  · revert i; rw [Fin.forall_fin_two]; exact ⟨along_Q0 D hl, along_Q1 D hl⟩
  · exact along_Qj D h0 h1 j

end

end NoiseWindows
