import NoiseWindows.AlongQ

/-! # The drift is a polynomial vector field with rational coefficients -/

noncomputable section

namespace NoiseWindows

open Complex St

/-- A real function on `ℝ^ι` given by a polynomial with rational coefficients. -/
def PolyQ {ι : Type*} [Fintype ι] (F : Eu ι → ℝ) : Prop :=
  ∃ p : MvPolynomial ι ℚ, ∀ S, F S = MvPolynomial.aeval (fun i => S i) p

namespace PolyQ
variable {ι : Type*} [Fintype ι] {F G : Eu ι → ℝ}

lemma const (c : ℚ) : PolyQ fun _ : Eu ι => (c : ℝ) := ⟨MvPolynomial.C c, fun S => by simp⟩
lemma nat (c : ℕ) : PolyQ fun _ : Eu ι => (c : ℝ) := ⟨MvPolynomial.C (c : ℚ), fun S => by simp⟩
lemma coord (i : ι) : PolyQ fun S : Eu ι => S i := ⟨MvPolynomial.X i, fun S => by simp⟩
lemma add (hF : PolyQ F) (hG : PolyQ G) : PolyQ fun S => F S + G S := by
  obtain ⟨p, hp⟩ := hF; obtain ⟨q, hq⟩ := hG
  exact ⟨p + q, fun S => by beta_reduce; rw [map_add, hp, hq]⟩
lemma mul (hF : PolyQ F) (hG : PolyQ G) : PolyQ fun S => F S * G S := by
  obtain ⟨p, hp⟩ := hF; obtain ⟨q, hq⟩ := hG
  exact ⟨p * q, fun S => by beta_reduce; rw [map_mul, hp, hq]⟩
lemma neg (hF : PolyQ F) : PolyQ fun S => -F S := by
  obtain ⟨p, hp⟩ := hF; exact ⟨-p, fun S => by beta_reduce; rw [map_neg, hp]⟩
lemma sub (hF : PolyQ F) (hG : PolyQ G) : PolyQ fun S => F S - G S := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg
lemma pow (hF : PolyQ F) (n : ℕ) : PolyQ fun S => F S ^ n := by
  obtain ⟨p, hp⟩ := hF; exact ⟨p ^ n, fun S => by beta_reduce; rw [map_pow, hp]⟩
lemma sum {I : Type*} (T : Finset I) {F : I → Eu ι → ℝ} (hF : ∀ i, PolyQ (F i)) :
    PolyQ fun S => ∑ i ∈ T, F i S := by
  choose p hp using hF; exact ⟨∑ i ∈ T, p i, fun S => by rw [map_sum]; simp only [hp]⟩
lemma congr (hF : PolyQ F) (h : ∀ S, G S = F S) : PolyQ G := by
  obtain ⟨p, hp⟩ := hF; exact ⟨p, fun S => by rw [h, hp]⟩
end PolyQ

variable {J : Type*} [Fintype J]

/-- `g^E F` is a polynomial for all large `E`. -/
def PolyG (F : St J → ℝ) : Prop := ∃ e : ℕ, ∀ E, e ≤ E → PolyQ fun S => gg S ^ E * F S

lemma polyQ_gg : PolyQ (gg (J := J)) := by
  have h := ((PolyQ.nat (ι := Idx J) 1).add ((PolyQ.coord (iA 0)).pow 2)).add
    ((PolyQ.coord (iA 1)).pow 2)
  exact h.congr fun S => by simp [gg]

lemma polyQ_rr : PolyQ (rr (J := J)) :=
  polyQ_gg.add (PolyQ.sum _ fun j => (PolyQ.coord (ix j)).pow 2)

namespace PolyG
variable {F G : St J → ℝ}

lemma of (hF : PolyQ F) : PolyG F := ⟨0, fun E _ => (polyQ_gg.pow E).mul hF⟩
lemma ginv : PolyG fun S : St J => (gg S)⁻¹ := ⟨1, fun E hE => by
  refine (polyQ_gg.pow (E - 1)).congr fun S => ?_
  have h := (gg_pos S).ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hE
  rw [Nat.add_sub_cancel_left, pow_add, pow_one]; field_simp⟩
lemma add (hF : PolyG F) (hG : PolyG G) : PolyG fun S => F S + G S := by
  obtain ⟨a, ha⟩ := hF; obtain ⟨b, hb⟩ := hG
  exact ⟨a + b, fun E hE => ((ha E (by omega)).add (hb E (by omega))).congr fun S => by ring⟩
lemma mul (hF : PolyG F) (hG : PolyG G) : PolyG fun S => F S * G S := by
  obtain ⟨a, ha⟩ := hF; obtain ⟨b, hb⟩ := hG
  refine ⟨a + b, fun E hE => ((ha (E - b) (by omega)).mul (hb b le_rfl)).congr fun S => ?_⟩
  have : gg S ^ E = gg S ^ (E - b) * gg S ^ b := by rw [← pow_add]; congr 1; omega
  rw [this]; ring
lemma congr (hF : PolyG F) (h : ∀ S, G S = F S) : PolyG G := by
  rw [show G = F from funext h]; exact hF
lemma const (c : ℚ) : PolyG fun _ : St J => (c : ℝ) := of (PolyQ.const c)
lemma nat (c : ℕ) : PolyG fun _ : St J => (c : ℝ) := of (PolyQ.nat c)
lemma neg (hF : PolyG F) : PolyG fun S => -F S :=
  ((const (-1)).mul hF).congr fun S => by push_cast; ring
lemma sub (hF : PolyG F) (hG : PolyG G) : PolyG fun S => F S - G S :=
  (hF.add hG.neg).congr fun S => by ring
lemma pow (hF : PolyG F) (n : ℕ) : PolyG fun S => F S ^ n := by
  induction n with
  | zero => exact (nat 1).congr fun S => by simp
  | succ n ih => exact (ih.mul hF).congr fun S => by rw [pow_succ]
lemma prod {I : Type*} (T : Finset I) {F : I → St J → ℝ} (hF : ∀ i, PolyG (F i)) :
    PolyG fun S => ∏ i ∈ T, F i S := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (nat 1).congr fun S => by simp
  | insert i T hi ih => exact ((hF i).mul ih).congr fun S => by rw [Finset.prod_insert hi]

lemma lam (j : J) : PolyG (lam (J := J) j) := (of ((PolyQ.coord (ix j)).pow 2)).mul ginv
lemma ratio : PolyG fun S : St J => rr S * (gg S)⁻¹ := (of polyQ_rr).mul ginv
lemma Lc (c : ℕ) : PolyG (Lc (J := J) c) := (nat c).mul ratio
lemma Bc (c p : ℕ) : PolyG (Bc (J := J) c p) := (nat c).mul (ratio.pow p)
lemma re : PolyG fun S : St J => (zeta S).re := by
  refine ((of (((PolyQ.coord (iA 0)).pow 2).sub ((PolyQ.coord (iA 1)).pow 2))).mul ginv).congr
    fun S => ?_
  simp [zeta, pow_two]
lemma im : PolyG fun S : St J => (zeta S).im := by
  refine ((of ((PolyQ.nat 2).mul ((PolyQ.coord (iA 0)).mul (PolyQ.coord (iA 1))))).mul ginv).congr
    fun S => ?_
  simp only [zeta, pow_two]; simp; left; ring
end PolyG

lemma polyG_Dn (D : Par J) : PolyG D.Dn := by
  have h1 := (PolyG.Lc (J := J) D.c0).sub (PolyG.nat 1)
  exact ((((PolyG.Lc D.c0).sub (h1.mul PolyG.re)).pow 2).add ((h1.mul PolyG.im).pow 2)).congr
    fun S => by simp [Par.Dn]

lemma polyG_Pl (P : MvPolynomial J ℤ) : PolyG fun S : St J => MvPolynomial.aeval (fun j => lam j S) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact (PolyG.const (a : ℚ)).congr fun S => by simp
  | add p q hp hq => exact (hp.add hq).congr fun S => by rw [map_add]
  | mul_X p j hp => exact (hp.mul (PolyG.lam j)).congr fun S => by rw [map_mul, MvPolynomial.aeval_X]

lemma polyG_Q (D : Par J) (i) : PolyG (D.Q i) := by
  have hM := (PolyG.nat (J := J) 1).add (PolyG.lam D.j0)
  rcases i with i | j
  · revert i; rw [Fin.forall_fin_two]
    refine ⟨polyG_Pl D.P, ?_⟩
    exact (hM.mul (((hM.pow 2).mul (PolyG.of (PolyQ.coord iu))).sub (PolyG.nat 1))).congr
      fun S => by simp [Par.Q]
  · exact (((PolyG.of ((PolyQ.coord (iz j 0)).pow 2)).add
      (PolyG.of ((PolyQ.coord (iz j 1)).pow 2))).sub (PolyG.nat 1)).congr fun S => by simp [Par.Q]

variable [DecidableEq J]

/-- `D γ = L² ζ - L (L-1) |ζ|²`: the geometric kernel times its denominator. -/
lemma Dn_gam (D : Par J) (h0 : 2 ≤ D.c0) (S : St J) : (D.Dn S : ℂ) * gam D.c0 S
    = (Lc D.c0 S : ℂ) ^ 2 * zeta S
      - (Lc D.c0 S * (Lc D.c0 S - 1) * ((zeta S).re ^ 2 + (zeta S).im ^ 2) : ℝ) := by
  have h2 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  have hL := Lc_ge h2 S
  have hq := qc_eq h2 S
  have h1 := one_le_Dn D h0 S
  have hD := Dn_eq D h0 S
  set w := (Lc D.c0 S : ℂ) * (1 - vc D.c0 S) with hw
  have hw' : w = (Lc D.c0 S : ℂ) - ((Lc D.c0 S - 1 : ℝ) : ℂ) * zeta S := by
    have : ((Lc D.c0 S : ℝ) : ℂ) * (qc D.c0 S : ℂ) = ((Lc D.c0 S - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hq, mul_sub, mul_one, mul_inv_cancel₀ (by linarith)]
    rw [hw]; unfold vc; linear_combination -(zeta S) * this
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hD; norm_num at hD; linarith
  have hv0 : (1 - vc D.c0 S) ≠ 0 := by
    intro h; apply hw0; rw [hw, h, mul_zero]
  have e1 : (D.Dn S : ℂ) = w * (starRingEnd ℂ) w := by
    rw [hD, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have e2 : w * gam D.c0 S = (Lc D.c0 S : ℂ) * zeta S := by
    unfold gam; rw [hw]; field_simp
  have e3 : (starRingEnd ℂ) w
      = (Lc D.c0 S : ℂ) - ((Lc D.c0 S - 1 : ℝ) : ℂ) * (starRingEnd ℂ) (zeta S) := by
    rw [hw']; simp
  have e4 : zeta S * (starRingEnd ℂ) (zeta S) = (((zeta S).re ^ 2 + (zeta S).im ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]; congr 1; ring
  rw [e1, e3]
  push_cast at e4 ⊢
  linear_combination ((Lc D.c0 S : ℂ) - ((Lc D.c0 S : ℂ) - 1) * (starRingEnd ℂ) (zeta S)) * e2
    - (Lc D.c0 S : ℂ) * ((Lc D.c0 S : ℂ) - 1) * e4

/-- **The drift is polynomial.** The exponents `E₁, E₂` do not depend on `N₁, …, N₄, l`. -/
theorem exists_poly (D : Par J) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) : ∃ E1 E2 : ℕ, ∀ N1 N2 N3 N4 l : ℕ,
    ∀ i, PolyQ fun S =>
      ({ D with E1 := E1, E2 := E2, N1 := N1, N2 := N2, N3 := N3, N4 := N4, l := l } : Par J).drift
        S i := by
  have hL := PolyG.Lc (J := J) D.c0
  have hDB := (polyG_Dn D).mul (PolyG.Bc (J := J) D.c1 D.p)
  obtain ⟨a1, h1'⟩ := hDB
  obtain ⟨a2, h2⟩ := polyG_Dn D
  have hz := (PolyG.re (J := J)).pow 2 |>.add ((PolyG.im (J := J)).pow 2)
  obtain ⟨a3, h3⟩ := ((hL.pow 2).mul PolyG.re).sub ((hL.mul (hL.sub (PolyG.nat 1))).mul hz)
  obtain ⟨a4, h4⟩ := (hL.pow 2).mul PolyG.im
  choose a5 h5 using fun j =>
    ((polyG_Dn D).mul (PolyG.Bc (J := J) D.c1 D.p)).mul ((PolyG.nat 1).add (PolyG.lam j))
  obtain ⟨b1, k1⟩ := PolyG.prod Finset.univ fun i =>
    (PolyG.nat (J := J) 1).add ((PolyG.nat 100).mul ((polyG_Q D i).pow 2))
  obtain ⟨b2, k2⟩ := (PolyG.nat (J := J) 1).sub PolyG.ginv
  set E1 := a1 + a2 + a3 + a4 + ∑ j, a5 j with hE1
  refine ⟨E1, b1 + b2, fun N1 N2 N3 N4 l => ?_⟩
  set D' : Par J := { D with E1 := E1, E2 := b1 + b2, N1 := N1, N2 := N2, N3 := N3, N4 := N4, l := l }
    with hD'
  have ha5 : ∀ j, a5 j ≤ E1 := fun j => by
    have := Finset.single_le_sum (f := a5) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
  have hB : ∀ S, D'.B S ≠ 0 := fun S => by
    have h : (1 : ℝ) ≤ D.c1 := by exact_mod_cast h1
    have := one_le_Bc (p := D.p) h S
    change Bc D.c1 D.p S ≠ 0; linarith
  have hr := polyQ_rr (J := J)
  have pom : PolyQ D'.om := ((hr.pow N1).mul (h1' E1 (by omega))).congr fun S => by
    change rr S ^ N1 * gg S ^ E1 * D.Dn S * Bc D.c1 D.p S = _; ring
  have prate : PolyQ D'.rate := ((hr.pow N1).mul (h2 E1 (by omega))).congr fun S => by
    change rr S ^ N1 * gg S ^ E1 * D.Dn S = _; ring
  have poml : ∀ j, PolyQ fun S => D'.om S * (1 + lam j S) := fun j =>
    ((hr.pow N1).mul (h5 j E1 (ha5 j))).congr fun S => by
      change rr S ^ N1 * gg S ^ E1 * D.Dn S * Bc D.c1 D.p S * (1 + lam j S) = _; push_cast; ring
  have egam : ∀ S, ((D'.rate S : ℝ) : ℂ) * gam D.c0 S = ((rr S ^ N1 * gg S ^ E1 : ℝ) : ℂ)
      * ((Lc D.c0 S : ℂ) ^ 2 * zeta S
      - (Lc D.c0 S * (Lc D.c0 S - 1) * ((zeta S).re ^ 2 + (zeta S).im ^ 2) : ℝ)) := by
    intro S
    rw [← Dn_gam D h0 S]
    change ((rr S ^ N1 * gg S ^ E1 * D.Dn S : ℝ) : ℂ) * _ = _
    push_cast; ring
  have pgre : PolyQ fun S => (((D'.rate S : ℝ) : ℂ) * gam D.c0 S).re :=
    ((hr.pow N1).mul (h3 E1 (by omega))).congr fun S => by
      rw [egam, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul]; push_cast; ring
  have pgim : PolyQ fun S => (((D'.rate S : ℝ) : ℂ) * gam D.c0 S).im :=
    ((hr.pow N1).mul (h4 E1 (by omega))).congr fun S => by
      rw [egam, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, ← Complex.ofReal_pow,
        Complex.im_ofReal_mul]; ring
  have ebz : ∀ j S, D'.bz j S = ((D'.om S * (1 + lam j S) : ℝ) : ℂ) * (I * zc j S)
      - (D'.rate S : ℂ) * zc j S + (D'.rate S : ℂ) * gam D.c0 S := by
    intro j S
    have hb : (D'.B S : ℂ) ≠ 0 := by exact_mod_cast hB S
    have e : D'.bz j S = (D'.rate S * D'.B S : ℝ) * ((I * (1 + lam j S) - (D'.B S : ℂ)⁻¹) * zc j S
      + (D'.B S : ℂ)⁻¹ * gam D.c0 S) := rfl
    have e2 : D'.om S = D'.rate S * D'.B S := rfl
    rw [e, e2]; push_cast; field_simp
  have pRf : PolyQ fun S : St J => Rf (S iy) :=
    ((PolyQ.nat 1).sub ((PolyQ.nat 4).mul (((PolyQ.nat 1).sub (PolyQ.coord iy)).pow 2))).congr
      fun S => by simp [Rf]
  have pK : PolyQ D'.K := ((PolyQ.nat 10).mul (hr.pow N2)).congr fun S => by
    change 10 * rr S ^ N2 = _; norm_num
  have pG : PolyQ D'.Ga := ((PolyQ.nat (10 + 2 * N2)).mul (hr.pow N3)).congr fun S => by
    change (10 + 2 * (N2 : ℝ)) * rr S ^ N3 = _; push_cast; ring
  have pH0 : PolyQ D'.H0 := (k1 (b1 + b2) (by omega)).congr fun S => by
    change gg S ^ (b1 + b2) * ∏ i, (1 + 100 * D.Q i S ^ 2) = _; push_cast; ring
  have pH1 : PolyQ D'.H1 := (k2 (b1 + b2) (by omega)).congr fun S => by
    change gg S ^ (b1 + b2) * (1 - (gg S)⁻¹) = _; push_cast; ring
  have hzre : ∀ j S, (zc (J := J) j S).re = S (iz j 0) := fun j S => by simp [zc]
  have hzim : ∀ j S, (zc (J := J) j S).im = S (iz j 1) := fun j S => by simp [zc]
  intro i
  rcases i with (i | j) | ((⟨j, i⟩) | i)
  · have pX : PolyQ fun S : St J => rr S ^ l * Rf (S iy) := (hr.pow l).mul pRf
    revert i; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · refine ((pX.mul (PolyQ.coord (iA 0))).add (pom.mul ((PolyQ.const (-1/2)).mul
        (PolyQ.coord (iA 1))))).congr fun S => ?_
      simp [Par.drift, e_apply, Xv, rotV, iX, Prod.ext_iff]; ring
    · refine ((pX.mul (PolyQ.coord (iA 1))).add (pom.mul ((PolyQ.const (1/2)).mul
        (PolyQ.coord (iA 0))))).congr fun S => ?_
      simp [Par.drift, e_apply, Xv, rotV, iX, Prod.ext_iff]; ring
  · refine (((hr.pow l).mul pRf).mul (PolyQ.coord (ix j))).congr fun S => ?_
    simp only [Par.drift]; simp [e_apply, Xv, rotV, iX]; left; left; rfl
  · revert i; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · refine ((((poml j).mul (PolyQ.coord (iz j 1))).neg).sub
        (prate.mul (PolyQ.coord (iz j 0)))).add pgre |>.congr fun S => ?_
      rw [show D'.drift S (Sum.inr (Sum.inl (j, 0))) = _ from drift_iz0 D' S j, ebz, Complex.add_re,
        Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_mul_re, hzre, hzim]
      ring
    · refine (((poml j).mul (PolyQ.coord (iz j 0))).sub
        (prate.mul (PolyQ.coord (iz j 1)))).add pgim |>.congr fun S => ?_
      rw [show D'.drift S (Sum.inr (Sum.inl (j, 1))) = _ from drift_iz1 D' S j, ebz, Complex.add_im,
        Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_im, hzre, hzim]
  · have c0 : PolyQ fun S => D'.drift S iZ :=
      ((pG.mul (PolyQ.coord iZ)).neg).congr fun S => drift_iZ D' S
    have c1 : PolyQ fun S => D'.drift S iu :=
      (pK.mul ((((PolyQ.nat 2).mul pG).mul ((PolyQ.coord iZ).pow 2)).sub
        (PolyQ.coord iu))).congr fun S => by rw [drift_iu]; push_cast; ring
    have c2 : PolyQ fun S => D'.drift S iy :=
      (((hr.pow N4)).mul (pH1.sub (pH0.mul (PolyQ.coord iy)))).congr fun S => by
        rw [drift_iy]; rfl
    fin_cases i
    exacts [c0, c1, c2]

end NoiseWindows
