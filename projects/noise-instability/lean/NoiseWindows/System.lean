import NoiseWindows.Response
import NoiseWindows.Filter

/-!
# The polynomial system

The drift is written in terms of the rational functions of `State` and `Response`; that it is a
polynomial with rational coefficients is proved in `Polynomiality`.
-/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The parameters: constants, the integer polynomial `P`, the index of the input variable, the
exponents that clear denominators, the exponents of the rates, and `l ∈ {0,1}`. -/
structure Par (J : Type*) where
  c0 : ℕ
  c1 : ℕ
  p : ℕ
  P : MvPolynomial J ℤ
  j0 : J
  E1 : ℕ
  E2 : ℕ
  N1 : ℕ
  N2 : ℕ
  N3 : ℕ
  N4 : ℕ
  l : ℕ

/-- The radial rate `R(y) = 1 - 4 (1-y)²`. -/
def Rf (y : ℝ) : ℝ := 1 - 4 * (1 - y) ^ 2

/-- The vector `X = (a, x)`. -/
def Xv (S : St J) : St J := ∑ i : Fin 2 ⊕ J, S (iX i) • e (iX i)

namespace Par

variable (D : Par J)

/-- `1/κ`. -/
def B (S : St J) : ℝ := Bc D.c1 D.p S
/-- `|L - (L-1) ζ|²`. -/
def Dn (S : St J) : ℝ :=
  (Lc D.c0 S - (Lc D.c0 S - 1) * (zeta S).re) ^ 2 + ((Lc D.c0 S - 1) * (zeta S).im) ^ 2
/-- The relaxation rate of the pointers, `ω κ`. -/
def rate (S : St J) : ℝ := rr S ^ D.N1 * gg S ^ D.E1 * D.Dn S
/-- The speed `ω` of the clock. -/
def om (S : St J) : ℝ := D.rate S * D.B S
/-- Steady response of pointer `j`. -/
def zs (j : J) (S : St J) : ℂ := zst D.c0 D.c1 D.p j S
/-- Drift of `z_j`. -/
def bz (j : J) (S : St J) : ℂ :=
  D.om S * ((I * (1 + lam j S) - (D.B S : ℂ)⁻¹) * zc j S + (D.B S : ℂ)⁻¹ * gam D.c0 S)
/-- Rate of the variance filter. -/
def K (S : St J) : ℝ := 10 * rr S ^ D.N2
/-- Rate of the variance sensor. -/
def Ga (S : St J) : ℝ := (10 + 2 * D.N2) * rr S ^ D.N3
/-- Rate of the last filter. -/
def Y (S : St J) : ℝ := rr S ^ D.N4

/-- The tested quantities: `P(λ)`, `M (M² u - 1)` with `M = 1 + λ_{j0}`, and `|z_j|² - 1`. -/
def Q : Fin 2 ⊕ J → St J → ℝ
  | .inl 0 => fun S => MvPolynomial.aeval (fun j => lam j S) D.P
  | .inl 1 => fun S => (1 + lam D.j0 S) * ((1 + lam D.j0 S) ^ 2 * S iu - 1)
  | .inr j => fun S => S (iz j 0) ^ 2 + S (iz j 1) ^ 2 - 1

/-- The target of `y`. -/
def f (S : St J) : ℝ := (1 - (gg S)⁻¹) * ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹
def H0 (S : St J) : ℝ := gg S ^ D.E2 * ∏ i, (1 + 100 * D.Q i S ^ 2)
def H1 (S : St J) : ℝ := gg S ^ D.E2 * (1 - (gg S)⁻¹)

/-- **The drift.** -/
def drift (S : St J) : St J :=
  (rr S ^ D.l * Rf (S iy)) • Xv S + D.om S • rotV S
    + ∑ j, ((D.bz j S).re • e (iz j 0) + (D.bz j S).im • e (iz j 1))
    + (-(D.Ga S * S iZ)) • e iZ + (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu)) • e iu
    + (D.Y S * (D.H1 S - D.H0 S * S iy)) • e iy

end Par

/-! ### Elementary facts -/

lemma norm_Xv_sq (S : St J) : ‖Xv S‖ ^ 2 = rr S - 1 := by
  have h : ∀ i, Xv S i = match i with | .inl i => S (iX i) | .inr _ => 0 := by
    intro i
    rcases i with i | i
    · rcases i with i | i
      · revert i; rw [Fin.forall_fin_two]; simp [Xv, e_apply, iX]
      · simp [Xv, e_apply, iX]
    · simp [Xv, e_apply, iX]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [h, Real.norm_eq_abs, sq_abs]
  rw [sum_sq_X]; simp

lemma norm_Xv_le (S : St J) : ‖Xv S‖ ≤ rr S := by
  have h := norm_Xv_sq S; have := one_le_rr S
  exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2

lemma norm_rotV_le (S : St J) : ‖rotV S‖ ≤ rr S := by
  have h0 := abs_le_of_sq_le_sq (show S (iA 0) ^ 2 ≤ rr S ^ 2 by
    nlinarith [sq_a_le 0 S, gg_le_rr S, one_le_rr S]) (rr_pos S).le
  have h1 := abs_le_of_sq_le_sq (show S (iA 1) ^ 2 ≤ rr S ^ 2 by
    nlinarith [sq_a_le 1 S, gg_le_rr S, one_le_rr S]) (rr_pos S).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
    abs_neg, abs_two]
  linarith

/-- `t = (y² - 4)₊`. -/
def ty (S : St J) : ℝ := max (S iy ^ 2 - 4) 0

lemma ty_nonneg (S : St J) : 0 ≤ ty S := le_max_right _ _

lemma abs_Rf_le (S : St J) : |Rf (S iy)| ≤ 41 * (1 + ty S) := by
  have h : S iy ^ 2 ≤ ty S + 4 := by have := le_max_left (S iy ^ 2 - 4) 0; unfold ty; linarith
  have := ty_nonneg S
  unfold Rf; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (S iy + 1), sq_nonneg (S iy - 1)]

lemma Rf_le_one (y : ℝ) : Rf y ≤ 1 := by unfold Rf; nlinarith [sq_nonneg (1 - y)]

/-! ### Derivatives along the drift -/

section along
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Par J)

lemma fderiv_drift (F : St J → V) (S : St J) :
    fderiv ℝ F S (D.drift S) = (rr S ^ D.l * Rf (S iy)) • fderiv ℝ F S (Xv S)
      + D.om S • fderiv ℝ F S (rotV S)
      + ∑ j, ((D.bz j S).re • pd (iz j 0) F S + (D.bz j S).im • pd (iz j 1) F S)
      + (-(D.Ga S * S iZ)) • pd iZ F S + (D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu)) • pd iu F S
      + (D.Y S * (D.H1 S - D.H0 S * S iy)) • pd iy F S := by
  simp only [Par.drift, map_add, map_smul, map_sum, pd]

/-- `F` depends on `X` only. -/
def XF (F : St J → V) : Prop := ∀ S S' : St J, (∀ i, S (iX i) = S' (iX i)) → F S = F S'

lemma XF.pd_eq {F : St J → V} (hF : XF F) (hd : Differentiable ℝ F) (i) (S : St J) :
    pd (.inr i) F S = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => F (S + t • e (.inr i))) (pd (.inr i) F S) 0 := by
    have h : HasDerivAt (fun t : ℝ => S + t • (e (.inr i) : St J)) (e (.inr i)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e (.inr i) : St J)).const_add S
    have hd' : HasFDerivAt F (fderiv ℝ F S) (S + (0:ℝ) • (e (.inr i) : St J)) := by
      simpa using (hd S).hasFDerivAt
    exact hd'.comp_hasDerivAt (0:ℝ) h
  have h2 : (fun t : ℝ => F (S + t • e (.inr i))) = fun _ => F S := by
    funext t; apply hF; intro i'; simp [e_apply, iX]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

lemma fderiv_drift_XF {F : St J → V} (hF : XF F) (hd : Differentiable ℝ F) (S : St J) :
    fderiv ℝ F S (D.drift S) = (rr S ^ D.l * Rf (S iy)) • fderiv ℝ F S (Xv S)
      + D.om S • fderiv ℝ F S (rotV S) := by
  rw [fderiv_drift]
  simp only [iz, iZ, iu, iy, hF.pd_eq hd, smul_zero, add_zero, Finset.sum_const_zero]

lemma norm_lap_le {F : St J → V} (hF : ContDiff ℝ 2 F) (S : St J) :
    ‖lap F S‖ ≤ Fintype.card (Idx J) * ‖fderiv ℝ (fderiv ℝ F) S‖ := by
  have h : ∀ i, ‖pd i (pd i F) S‖ ≤ ‖fderiv ℝ (fderiv ℝ F) S‖ := by
    intro i
    have h1 : DifferentiableAt ℝ (fderiv ℝ F) S :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) S
    have : pd i (pd i F) S = fderiv ℝ (fderiv ℝ F) S (e i) (e i) := by
      show fderiv ℝ (fun y => fderiv ℝ F y (e i)) S (e i) = _
      rw [fderiv_clm_apply h1 (differentiableAt_const _)]; simp
    rw [this]
    have h2 := (fderiv ℝ (fderiv ℝ F) S).le_opNorm (e i)
    have h3 := (fderiv ℝ (fderiv ℝ F) S (e i)).le_opNorm (e i)
    rw [norm_e, mul_one] at h2 h3
    exact h3.trans h2
  calc ‖lap F S‖ ≤ ∑ i, ‖pd i (pd i F) S‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Idx J, ‖fderiv ℝ (fderiv ℝ F) S‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

lemma norm_pd_le (F : St J → V) (i) (S : St J) : ‖pd i F S‖ ≤ ‖fderiv ℝ F S‖ := by
  have := (fderiv ℝ F S).le_opNorm (e i); rwa [norm_e, mul_one] at this

lemma sum_pd_sq_le (F : St J → V) (S : St J) :
    ∑ i, ‖pd i F S‖ ^ 2 ≤ Fintype.card (Idx J) * ‖fderiv ℝ F S‖ ^ 2 := by
  calc _ ≤ ∑ _i : Idx J, ‖fderiv ℝ F S‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := norm_pd_le F i S; gcongr
    _ = _ := by simp

/-- The generator on a function of `X`, up to the rotation. The constants do not depend on the
rates. -/
theorem gen_XF {F : St J → V} (hX : XF F) (hF : PB rr F) : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ D : Par J, D.l ≤ 1 → ∀ s : ℝ, 0 ≤ s → ∀ S,
      ‖gen D.drift s F S - D.om S • fderiv ℝ F S (rotV S)‖
        ≤ C * (1 + s) * rr S ^ K * (1 + ty S) := by
  obtain ⟨dF, C, K, hC, h⟩ := hF
  refine ⟨(41 + Fintype.card (Idx J)) * C, K + 2, by positivity, fun D hl s hs S => ?_⟩
  have hr := one_le_rr S
  have ht := ty_nonneg S
  rw [gen, fderiv_drift_XF D hX (diff_of dF)]
  have e1 : ((rr S ^ D.l * Rf (S iy)) • fderiv ℝ F S (Xv S) + D.om S • fderiv ℝ F S (rotV S)
      + (s / 2) • lap F S) - D.om S • fderiv ℝ F S (rotV S)
      = (rr S ^ D.l * Rf (S iy)) • fderiv ℝ F S (Xv S) + (s / 2) • lap F S := by abel
  rw [e1]
  have hl' : rr S ^ D.l ≤ rr S := by
    calc rr S ^ D.l ≤ rr S ^ 1 := pow_le_pow_right₀ hr hl
      _ = _ := pow_one _
  have b1 : ‖(rr S ^ D.l * Rf (S iy)) • fderiv ℝ F S (Xv S)‖
      ≤ (rr S * (41 * (1 + ty S))) * (C * rr S ^ K * rr S) := by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    · exact abs_Rf_le S
    · exact (fderiv ℝ F S).le_of_opNorm_le_of_le (h S).h1 (norm_Xv_le S)
  have b2 : ‖(s / 2) • lap F S‖ ≤ s * (Fintype.card (Idx J) * (C * rr S ^ K)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := (norm_lap_le dF S).trans
      (mul_le_mul_of_nonneg_left (h S).h2 (Nat.cast_nonneg (Fintype.card (Idx J))))
    have h0 : 0 ≤ ‖lap F S‖ := norm_nonneg _
    calc s / 2 * ‖lap F S‖ ≤ s * ‖lap F S‖ := by gcongr; linarith
      _ ≤ _ := by gcongr
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have hK : 0 ≤ C * rr S ^ K := by positivity
  have hr2 : 1 ≤ rr S ^ 2 := one_le_pow₀ hr
  have e2 : (41 + (Fintype.card (Idx J) : ℝ)) * C * (1 + s) * rr S ^ (K + 2) * (1 + ty S)
      = (rr S * (41 * (1 + ty S))) * (C * rr S ^ K * rr S) * (1 + s)
        + (1 + s) * (Fintype.card (Idx J) * (C * rr S ^ K)) * (rr S ^ 2 * (1 + ty S)) := by ring
  rw [e2]
  have h3 : 1 ≤ rr S ^ 2 * (1 + ty S) := one_le_mul_of_one_le_of_one_le hr2 (by linarith)
  refine add_le_add (le_mul_of_one_le_right (by positivity) (by linarith)) ?_
  calc s * (Fintype.card (Idx J) * (C * rr S ^ K))
      ≤ (1 + s) * (Fintype.card (Idx J) * (C * rr S ^ K)) * 1 := by
        rw [mul_one]; gcongr; linarith
    _ ≤ _ := by gcongr

end along

/-! ### The coordinates of the drift -/

section coords
variable (D : Par J) (S : St J)

lemma Xv_inr (i) : Xv S (.inr i) = 0 := by simp [Xv, e_apply, iX]
lemma rotV_inr (i) : rotV S (.inr i) = 0 := by simp [rotV, e_apply]

lemma drift_iZ : D.drift S iZ = -(D.Ga S * S iZ) := by
  simp [Par.drift, e_apply, Xv_inr, rotV_inr]
lemma drift_iu : D.drift S iu = D.K S * (2 * D.Ga S * S iZ ^ 2 - S iu) := by
  simp [Par.drift, e_apply, Xv_inr, rotV_inr]
lemma drift_iy : D.drift S iy = D.Y S * (D.H1 S - D.H0 S * S iy) := by
  simp [Par.drift, e_apply, Xv_inr, rotV_inr]
lemma drift_iz0 (j : J) : D.drift S (iz j 0) = (D.bz j S).re := by
  simp [Par.drift, e_apply, Xv_inr, rotV_inr, Prod.ext_iff]
lemma drift_iz1 (j : J) : D.drift S (iz j 1) = (D.bz j S).im := by
  simp [Par.drift, e_apply, Xv_inr, rotV_inr, Prod.ext_iff]

end coords

/-- The generator of a coordinate-linear function. -/
lemma gen_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : St J → St J) (s : ℝ)
    (L : St J →L[ℝ] V) (S : St J) : gen b s (fun S => L S) S = L (b S) := by
  have h : ∀ i, pd i (fun S => L S) = fun _ => L (e i) := by
    intro i; funext S; simp [pd]
  have h2 : lap (fun S => L S) S = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h i]; simp [pd]
  rw [gen, h2, smul_zero, add_zero, L.fderiv]

/-! ### Functions of `X` -/

lemma XF_gg : XF (gg (J := J)) := fun S S' h => by unfold gg; rw [h (.inl 0), h (.inl 1)]
lemma XF_rr : XF (rr (J := J)) := fun S S' h => by
  unfold rr; rw [XF_gg S S' h]; simp only [fun j => h (.inr j)]
lemma XF_lam (j : J) : XF (lam (J := J) j) := fun S S' h => by
  unfold lam; rw [XF_gg S S' h, h (.inr j)]
lemma XF_zeta : XF (zeta (J := J)) := fun S S' h => by
  unfold zeta; rw [XF_gg S S' h, h (.inl 0), h (.inl 1)]
lemma XF_zst (c0 c1 : ℝ) (p : ℕ) (j : J) : XF (zst (J := J) c0 c1 p j) := fun S S' h => by
  simp only [zst, Ft, vc, qc, beta, Bc, XF_gg S S' h, XF_rr S S' h, XF_zeta S S' h, XF_lam j S S' h]

section rates
variable (D : Par J)

lemma Dn_eq (h0 : 2 ≤ D.c0) (S : St J) :
    D.Dn S = ‖(Lc D.c0 S : ℂ) * (1 - vc D.c0 S)‖ ^ 2 := by
  have h2 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  have hL := Lc_ge h2 S
  have hq := qc_eq h2 S
  have e : (Lc D.c0 S : ℂ) * (1 - vc D.c0 S) = (Lc D.c0 S : ℂ) - ((Lc D.c0 S - 1 : ℝ) : ℂ) * zeta S := by
    have : ((Lc D.c0 S : ℝ) : ℂ) * (qc D.c0 S : ℂ) = ((Lc D.c0 S - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hq, mul_sub, mul_one, mul_inv_cancel₀ (by linarith)]
    unfold vc; linear_combination -(zeta S) * this
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Par.Dn]; ring

lemma one_le_Dn (h0 : 2 ≤ D.c0) (S : St J) : 1 ≤ D.Dn S := by
  have h2 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  have hL := Lc_ge h2 S
  have hq := qc_eq h2 S
  rw [Dn_eq D h0]
  refine one_le_pow₀ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : 1 - ‖vc D.c0 S‖ ≤ ‖1 - vc D.c0 S‖ := by
    have := norm_sub_norm_le (1 : ℂ) (vc D.c0 S); simpa using this
  have h3 := norm_vc_le h2 S
  have h4 : Lc D.c0 S * (Lc D.c0 S)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  nlinarith

lemma le_rate (h0 : 2 ≤ D.c0) (S : St J) : rr S ^ D.N1 ≤ D.rate S := by
  have h1 := one_le_Dn D h0 S
  have h2 : 1 ≤ gg S ^ D.E1 := one_le_pow₀ (one_le_gg S)
  have h3 : 0 < rr S ^ D.N1 := pow_pos (rr_pos S) _
  unfold Par.rate
  calc rr S ^ D.N1 = rr S ^ D.N1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma one_le_prod (S : St J) : 1 ≤ ∏ i, (1 + 100 * D.Q i S ^ 2) := by
  have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ => (1 : ℝ))
    (g := fun i => 1 + 100 * D.Q i S ^ 2) (fun _ _ => zero_le_one)
    fun i _ => by nlinarith [sq_nonneg (D.Q i S)]
  simpa using this

lemma one_le_H0 (S : St J) : 1 ≤ D.H0 S :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_gg S)) (one_le_prod D S)

lemma H0_mul_f (S : St J) : D.H0 S * D.f S = D.H1 S := by
  have h := one_le_prod D S
  have h2 : (∏ i, (1 + 100 * D.Q i S ^ 2)) * ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib]; exact mul_inv_cancel₀ (by linarith)
  unfold Par.H0 Par.f Par.H1
  linear_combination (gg S ^ D.E2 * (1 - (gg S)⁻¹)) * h2

lemma ginv_mem (S : St J) : 0 < (gg S)⁻¹ ∧ (gg S)⁻¹ ≤ 1 :=
  ⟨inv_pos.2 (gg_pos S), inv_le_one_of_one_le₀ (one_le_gg S)⟩

lemma factor_mem (i) (S : St J) : 0 < (1 + 100 * D.Q i S ^ 2)⁻¹ ∧ (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (D.Q i S)])⟩

lemma f_mem (S : St J) : 0 ≤ D.f S ∧ D.f S ≤ 1 := by
  have h := ginv_mem S
  have h1 : 0 ≤ ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ => (factor_mem D i S).1.le
  have h2 : ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ 1 :=
    Finset.prod_le_one (fun i _ => (factor_mem D i S).1.le) fun i _ => (factor_mem D i S).2
  unfold Par.f
  exact ⟨mul_nonneg (by linarith) h1, mul_le_one₀ (by linarith) h1 h2⟩

end rates

end NoiseWindows
