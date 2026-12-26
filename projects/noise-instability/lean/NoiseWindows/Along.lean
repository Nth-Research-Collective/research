import NoiseWindows.AlongQ

/-! # The target `f` along the drift, and the last filter `w_y = 10 (y - f)` -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

section
variable (D : Par J)

/-- `1/(1+100 Q²)` along the drift. -/
lemma along_factor (hl : D.l ≤ 1) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) (i) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ n S,
      |fderiv ℝ (fun S => (1 + 100 * D.Q i S ^ 2)⁻¹) S ((D.setN n).drift S)|
        ≤ C * rr S ^ K * (1 + ty S + S iZ ^ 2) := by
  obtain ⟨C, K, hC, h⟩ := along_Q D hl h0 h1 i
  refine ⟨400 * C, K, by positivity, fun n S => ?_⟩
  have dQ := diff_of (tame_Q D i).1 S
  set q := D.Q i S with hq
  have hp : 0 < 1 + 100 * q ^ 2 := by positivity
  have k : HasDerivAt (fun t : ℝ => (1 + 100 * t ^ 2)⁻¹) (-(200 * q) / (1 + 100 * q ^ 2) ^ 2) q := by
    have := (((hasDerivAt_pow 2 q).const_mul 100).const_add 1).inv hp.ne'
    refine HasDerivAt.congr_deriv
      (show HasDerivAt (fun t : ℝ => (1 + 100 * t ^ 2)⁻¹) _ q from this) ?_
    norm_num; ring_nf
  have k2 : fderiv ℝ (fun S => (1 + 100 * D.Q i S ^ 2)⁻¹) S
      = (-(200 * q) / (1 + 100 * q ^ 2) ^ 2) • fderiv ℝ (D.Q i) S :=
    (k.comp_hasFDerivAt S dQ.hasFDerivAt).fderiv
  rw [k2, smul_apply, smul_eq_mul, abs_mul]
  have q1 : |-(200 * q) / (1 + 100 * q ^ 2) ^ 2| * (1 + |q|) ≤ 400 := by
    have ht2 : |q| ^ 2 = q ^ 2 := sq_abs q
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 200),
      abs_of_pos (pow_pos hp 2), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp 2), ← ht2]
    nlinarith [sq_nonneg (|q| - 1), pow_nonneg (abs_nonneg q) 4, abs_nonneg q]
  have hr := rr_pos S; have ht := ty_nonneg S
  calc _ ≤ |-(200 * q) / (1 + 100 * q ^ 2) ^ 2|
        * (C * rr S ^ K * (1 + |q|) * (1 + ty S + S iZ ^ 2)) := by gcongr; exact h n S
    _ = (|-(200 * q) / (1 + 100 * q ^ 2) ^ 2| * (1 + |q|))
        * (C * rr S ^ K * (1 + ty S + S iZ ^ 2)) := by ring
    _ ≤ 400 * (C * rr S ^ K * (1 + ty S + S iZ ^ 2)) := by gcongr
    _ = _ := by ring

omit D [DecidableEq J] in
/-- Leibniz bound for a product of factors in `[0,1]`. -/
lemma fderiv_prod_le {I : Type*} (T : Finset I) {F : I → St J → ℝ}
    (hd : ∀ i, Differentiable ℝ (F i)) (h0 : ∀ i S, 0 ≤ F i S) (h1 : ∀ i S, F i S ≤ 1)
    (S v : St J) : |fderiv ℝ (fun S => ∏ i ∈ T, F i S) S v| ≤ ∑ i ∈ T, |fderiv ℝ (F i) S v| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have dP : Differentiable ℝ fun S => ∏ i ∈ T, F i S := by
      intro S
      exact (HasFDerivAt.finsetProd (u := T) (g := F) fun i _ =>
        (hd i S).hasFDerivAt).differentiableAt
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [fderiv_fun_mul (hd i S) (dP S)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have p0 : 0 ≤ ∏ i ∈ T, F i S := Finset.prod_nonneg fun i _ => h0 i S
    have p1 : ∏ i ∈ T, F i S ≤ 1 := Finset.prod_le_one (fun i _ => h0 i S) fun i _ => h1 i S
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 i S), abs_of_nonneg p0, add_comm]
    refine add_le_add ?_ ?_
    · exact mul_le_of_le_one_left (abs_nonneg _) p1
    · exact (mul_le_of_le_one_left (abs_nonneg _) (h1 i S)).trans ih

/-- **The generator of `f`** is polynomially bounded, uniformly in the last exponent. -/
theorem gen_f_le (hl : D.l ≤ 1) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ n, ∀ s : ℝ, 0 ≤ s → ∀ S,
      |gen (D.setN n).drift s D.f S| ≤ C * (1 + s) * rr S ^ K * (1 + ty S + S iZ ^ 2) := by
  choose C K hC h using along_factor D hl h0 h1
  obtain ⟨Cg, Kg, hCg, hg⟩ := along_XF D hl PB_onesub (fun S S' h => by rw [XF_gg S S' h])
    (fun S θ => by rw [gg_rotC])
  obtain ⟨df, Cf, Kf, hCf, hf⟩ := PB_f D
  set k := ∑ i, K i with hk
  set n0 : ℝ := ((Fintype.card (Idx J) : ℕ) : ℝ) with hn0
  have hn0' : 0 ≤ n0 := Nat.cast_nonneg _
  refine ⟨∑ i, C i + Cg + n0 * Cf, k + Kg + Kf,
    add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hC i) hCg) (by positivity),
    fun n s hs S => ?_⟩
  have hr := one_le_rr S; have ht := ty_nonneg S
  set T := 1 + ty S + S iZ ^ 2 with hT
  have hz := sq_nonneg (S iZ)
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  set v := (D.setN n).drift S with hv
  have dF : ∀ i, Differentiable ℝ fun S => (1 + 100 * D.Q i S ^ 2)⁻¹ := fun i =>
    diff_of (PB_factor D i).1
  have dP : Differentiable ℝ fun S => ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ :=
    diff_of (PB.prod one_le_rr _ (PB_factor D)).1
  have e1 : fderiv ℝ D.f S v = (1 - (gg S)⁻¹) * fderiv ℝ (fun S => ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹) S v
      + (∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹) * fderiv ℝ (fun S => 1 - (gg S)⁻¹) S v := by
    have : D.f = fun S => (1 - (gg S)⁻¹) * ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ := rfl
    rw [this, fderiv_fun_mul (diff_of PB_onesub.1 S) (dP S)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have g01 := ginv_mem S
  have p0 : 0 ≤ ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ => (factor_mem D i S).1.le
  have p1 : ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ 1 :=
    Finset.prod_le_one (fun i _ => (factor_mem D i S).1.le) fun i _ => (factor_mem D i S).2
  have a1 : |fderiv ℝ (fun S => ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹) S v|
      ≤ (∑ i, C i) * rr S ^ (k + Kg + Kf) * T := by
    refine (fderiv_prod_le Finset.univ dF (fun i S => (factor_mem D i S).1.le)
      (fun i S => (factor_mem D i S).2) S v).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (h i n S).trans ?_
    have hki : K i ≤ k := Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (bump one_le_rr (hC i) le_rfl (by omega) S) (by linarith)
  have a2 : |fderiv ℝ (fun S => 1 - (gg S)⁻¹) S v| ≤ Cg * rr S ^ (k + Kg + Kf) * T := by
    refine (hg n S).trans ?_
    calc Cg * rr S ^ Kg * (1 + ty S) ≤ Cg * rr S ^ (k + Kg + Kf) * (1 + ty S) :=
          mul_le_mul_of_nonneg_right (bump one_le_rr hCg le_rfl (by omega) S) (by linarith)
      _ ≤ _ := by gcongr; rw [hT]; linarith
  have a3 : |fderiv ℝ D.f S v| ≤ (∑ i, C i) * rr S ^ (k + Kg + Kf) * T
      + Cg * rr S ^ (k + Kg + Kf) * T := by
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (gg S)⁻¹)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans a1
    · rw [abs_mul, abs_of_nonneg p0]
      exact (mul_le_of_le_one_left (abs_nonneg _) p1).trans a2
  have a4 : |lap D.f S| ≤ n0 * Cf * rr S ^ (k + Kg + Kf) * T := by
    have h2 : |lap D.f S| ≤ n0 * (Cf * rr S ^ Kf) :=
      (norm_lap_le df S).trans (mul_le_mul_of_nonneg_left (hf S).h2 hn0')
    calc |lap D.f S| ≤ n0 * (Cf * rr S ^ (k + Kg + Kf)) :=
          h2.trans (mul_le_mul_of_nonneg_left (bump one_le_rr hCf le_rfl (by omega) S) hn0')
      _ = n0 * Cf * rr S ^ (k + Kg + Kf) * 1 := by ring
      _ ≤ _ := by gcongr
  rw [gen, smul_eq_mul]
  have a5 : |fderiv ℝ D.f S v + s / 2 * lap D.f S| ≤ |fderiv ℝ D.f S v| + s / 2 * |lap D.f S| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / 2)]
  set X := rr S ^ (k + Kg + Kf) * T with hX
  have hX0 : 0 ≤ X := by positivity
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  have b1 : s / 2 * |lap D.f S| ≤ s * (n0 * Cf * X) := by
    calc s / 2 * |lap D.f S| ≤ s * |lap D.f S| := by gcongr; linarith
      _ ≤ s * (n0 * Cf * rr S ^ (k + Kg + Kf) * T) := by gcongr
      _ = _ := by rw [hX]; ring
  have b2 : |fderiv ℝ D.f S v| ≤ (∑ i, C i + Cg) * X := a3.trans (le_of_eq (by rw [hX]; ring))
  have b3 : 0 ≤ s * ((∑ i, C i + Cg) * X) := by positivity
  have b4 : 0 ≤ n0 * Cf * X := by positivity
  calc _ ≤ _ := a5
    _ ≤ (∑ i, C i + Cg) * X + s * (n0 * Cf * X) := add_le_add b2 b1
    _ ≤ (∑ i, C i + Cg + n0 * Cf) * (1 + s) * X := by linarith
    _ = _ := by rw [hX]; ring

/-- The deviation of `y` from its target. -/
def _root_.NoiseWindows.Par.wy (S : St J) : ℝ := 10 * (S iy - D.f S)

/-- **Estimate for the last filter.** -/
theorem pen_target (hl : D.l ≤ 1) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ n, 2 * K + 1 ≤ n → ContDiff ℝ 2 (D.setN n).wy ∧
      ∀ s : ℝ, 0 ≤ s → ∀ S,
        gen (D.setN n).drift s (fun S => Gf (‖(D.setN n).wy S‖ ^ 2)) S
          ≤ -(D.setN n).Y S * (‖(D.setN n).wy S‖ ^ 2 * Gf1 (‖(D.setN n).wy S‖ ^ 2))
            + C * (1 + s) ^ 2 * ((rr S)⁻¹ + ty S ^ 4 + (S iZ ^ 2) ^ 4) := by
  obtain ⟨C1, K1, hC1, H1⟩ := gen_f_le D hl h0 h1
  obtain ⟨df, C2, K2, hC2, H2⟩ := PB_f D
  set n0 : ℝ := ((Fintype.card (Idx J) : ℕ) : ℝ) with hn0
  have hn0' : 0 ≤ n0 := Nat.cast_nonneg _
  set E0 : ℝ := 10 * C1 + n0 * (10 * (1 + C2)) ^ 2 with hE0
  have hE0' : 0 ≤ E0 := by positivity
  have dw : ContDiff ℝ 2 D.wy := contDiff_const.mul ((contDiff_coord _).sub df)
  refine ⟨378 * E0 ^ 2, K1 + 2 * K2, by positivity, fun n hN => ⟨dw, fun s hs S => ?_⟩⟩
  have hr := one_le_rr S
  have ht := ty_nonneg S
  have hz := sq_nonneg (S iZ)
  have hYe : (D.setN n).Y S = rr S ^ n := rfl
  have hwe : (D.setN n).wy = D.wy := rfl
  rw [hYe, hwe]
  have hY0 : 0 < rr S ^ n := pow_pos (rr_pos S) _
  set T := 1 + ty S + S iZ ^ 2 with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  set ρ := rr S ^ (K1 + 2 * K2) with hρ
  have hgen : gen (D.setN n).drift s D.wy S
      = -(rr S ^ n * D.H0 S) * D.wy S - 10 * gen (D.setN n).drift s D.f S := by
    have e : D.wy = fun S => (10 : ℝ) • (S iy + (-1 : ℝ) • D.f S) := by
      funext S; simp [Par.wy, sub_eq_add_neg]
    rw [e, gen_const_smul ((contDiff_coord _).add (df.const_smul _)),
      gen_add (contDiff_coord _) (df.const_smul _), gen_const_smul df, gen_coord, drift_iy]
    have hH0 : (D.setN n).H0 S = D.H0 S := rfl
    have hH1 : (D.setN n).H1 S = D.H1 S := rfl
    rw [hH0, hH1, hYe, ← H0_mul_f]
    simp only [smul_eq_mul]; ring
  have E1 : 10 * |gen (D.setN n).drift s D.f S| ≤ (1 + s) * (10 * C1) * ρ * T := by
    calc 10 * |gen (D.setN n).drift s D.f S| ≤ 10 * (C1 * (1 + s) * ρ * T) := by
          gcongr
          refine (H1 n s hs S).trans ?_
          gcongr; exact pow_le_pow_right₀ hr (by omega)
      _ = _ := by ring
  have E2 : s * ∑ i, ‖pd i D.wy S‖ ^ 2 ≤ (1 + s) * (n0 * (10 * (1 + C2)) ^ 2) * ρ * T := by
    have hf : ‖fderiv ℝ D.wy S‖ ≤ 10 * (1 + C2) * rr S ^ K2 := by
      have k1 : HasFDerivAt D.wy ((10 : ℝ) • (pr iy - fderiv ℝ D.f S)) S :=
        (((pr (J := J) iy).hasFDerivAt (x := S)).sub (diff_of df S).hasFDerivAt).const_smul (10 : ℝ)
      rw [k1.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
      gcongr
      have h1r : 1 ≤ rr S ^ K2 := one_le_pow₀ hr
      calc _ ≤ 1 + C2 * rr S ^ K2 := norm_sub_le_of_le (norm_pr_le _) (H2 S).h1
        _ ≤ _ := by linarith
    calc s * ∑ i, ‖pd i D.wy S‖ ^ 2 ≤ s * (n0 * ‖fderiv ℝ D.wy S‖ ^ 2) := by
          gcongr; exact sum_pd_sq_le _ S
      _ ≤ (1 + s) * (n0 * (10 * (1 + C2) * rr S ^ K2) ^ 2) := by gcongr; linarith
      _ = (1 + s) * (n0 * (10 * (1 + C2)) ^ 2) * rr S ^ (2 * K2) * 1 := by rw [pow_mul']; ring
      _ ≤ _ := by gcongr; exact pow_le_pow_right₀ hr (by omega)
  have hp1 : 0 ≤ (1 + s) * (10 * C1) * ρ * T := by positivity
  have hp2 : 0 ≤ (1 + s) * (n0 * (10 * (1 + C2)) ^ 2) * ρ * T := by positivity
  have hEsum : (1 + s) * E0 * ρ * T = (1 + s) * (10 * C1) * ρ * T
      + (1 + s) * (n0 * (10 * (1 + C2)) ^ 2) * ρ * T := by rw [hE0]; ring
  have F1 : inner ℝ (D.wy S) (gen (D.setN n).drift s D.wy S)
      ≤ -rr S ^ n * ‖D.wy S‖ ^ 2 + ((1 + s) * E0 * ρ * T) * ‖D.wy S‖ := by
    rw [hgen, inner_real, Real.norm_eq_abs, sq_abs]
    have h2 : -(10 * gen (D.setN n).drift s D.f S * D.wy S) ≤ ((1 + s) * E0 * ρ * T) * |D.wy S| := by
      calc _ ≤ |10 * gen (D.setN n).drift s D.f S * D.wy S| := neg_le_abs _
        _ = 10 * |gen (D.setN n).drift s D.f S| * |D.wy S| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : rr S ^ n * D.wy S ^ 2 ≤ rr S ^ n * D.H0 S * D.wy S ^ 2 := by
      have := one_le_H0 D S
      gcongr; exact le_mul_of_one_le_right hY0.le this
    linarith
  have Fl := filter_lemma hs dw S hY0 F1 (E2.trans (by linarith))
  have hab := absorb (C := (1 + s) * E0) (A := rr S ^ n) hr ht hz le_rfl hN
  exact Fl.trans (add_le_add le_rfl (hab.trans (le_of_eq (by ring))))

end

end NoiseWindows
