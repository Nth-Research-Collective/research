import NoiseWindows.ODEBasic

/-! # The equation without noise: boundedness, convergence and stability -/

noncomputable section

namespace NoiseWindows

open Complex St Set Filter Topology

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

omit [DecidableEq J] in
lemma norm_sq_split (S : St J) : ‖S‖ ^ 2
    = (rr S - 1) + ∑ j, ‖zc j S‖ ^ 2 + S iZ ^ 2 + S iu ^ 2 + S iy ^ 2 := by
  have h : ‖S‖ ^ 2 = ∑ i : Fin 2 ⊕ J, S (iX i) ^ 2 + ∑ i, S (.inr i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [h, sum_sq_X, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, norm_zc_sq]; ring

section
variable (hl : D.Fast) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) {I : Set ℝ} (hI : Start I) {S : ℝ → St J}
  (hS : Sol D.drift I S)

include hI in
/-- The clock `θ' = r^l`, `θ(0) = 0`. -/
lemma exists_clock (hR : ∀ t ∈ I, ∃ t', t < t' ∧ t' ∈ I) (hS : ContinuousOn S I) (l : ℕ) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ContinuousOn θ I ∧
      (∀ t ∈ I, HasDerivWithinAt θ (rr (S t) ^ l) (Ici t) t) ∧ ∀ t ∈ I, t ≤ θ t := by
  have hc : ContinuousOn (fun t => rr (S t) ^ l) I :=
    ((PB_rr (J := J)).1.continuous.comp_continuousOn hS).pow l
  obtain ⟨h1, h2⟩ := integral_deriv hI hR hc
  refine ⟨_, by simp, h1, h2, fun t ht => ?_⟩
  have h0t : 0 ≤ t := hI.1 ht
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := t)
    (f := fun _ => (1 : ℝ)) h0t (by simp)
    ((hc.mono (hI.2 t ht)).intervalIntegrable_of_Icc h0t)
    fun x _ => one_le_pow₀ (one_le_rr (S x))
  simpa using this

include hI hS in
/-- A barrier for `F(S) e^{cθ}`. -/
lemma clock_barrier {θ : ℝ → ℝ} (hθ0 : θ 0 = 0) (hθc : ContinuousOn θ I)
    (hθ : ∀ t ∈ I, HasDerivWithinAt θ (rr (S t) ^ D.l) (Ici t) t) {F : St J → ℝ}
    (hF : ContDiff ℝ 2 F) (c B : ℝ) (hB : F (S 0) ≤ B)
    (h : ∀ t ∈ I, F (S t) * Real.exp (c * θ t) = B →
      gen D.drift 0 F (S t) + c * rr (S t) ^ D.l * F (S t) < 0) :
    ∀ t ∈ I, F (S t) * Real.exp (c * θ t) ≤ B := by
  obtain ⟨k, d⟩ := hS.comp hF
  intro t ht
  refine barrier hI le_rfl (k.mul ((continuousOn_const.mul hθc).rexp))
    (fun t ht => (d t ht).mul ((hθ t ht).const_mul c).exp) (B := fun _ => B) (B' := fun _ => 0)
    (fun t => hasDerivAt_const t B) (by simpa [hθ0] using hB) (fun t ht _ he => ?_) t ht (hI.1 ht)
  have e : gen D.drift 0 F (S t) * Real.exp (c * θ t)
      + F (S t) * (Real.exp (c * θ t) * (c * rr (S t) ^ D.l))
      = (gen D.drift 0 F (S t) + c * rr (S t) ^ D.l * F (S t)) * Real.exp (c * θ t) := by ring
  refine lt_of_eq_of_lt e (mul_neg_of_neg_of_pos (h t ht he) (Real.exp_pos _))

lemma exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

include hl hI hS

/-- **A priori bounds.** `r` stays bounded, `y ≤ 1/4` for large times, and `u + 2q`, `2q` decay. -/
lemma ode_core (hR : ∀ t ∈ I, ∃ t', t < t' ∧ t' ∈ I) : ∃ ρ T : ℝ, 0 < ρ ∧
    (∀ t ∈ I, rr (S t) ≤ ρ) ∧ (∀ t ∈ I, T ≤ t → S t iy ≤ 1 / 4) ∧
    ∀ t ∈ I, 2 * D.q (S t) ≤ (|S 0 iu| + 2 * D.q (S 0) + 1) * Real.exp (-9 * t) ∧
      S t iu + 2 * D.q (S t) ≤ (|S 0 iu| + 2 * D.q (S 0) + 1) * Real.exp (-9 * t) := by
  obtain ⟨θ, hθ0, hθc, hθ, hθt⟩ := exists_clock hI hR hS.cont D.l
  have bar := fun {F : St J → ℝ} (hF : ContDiff ℝ 2 F) c B => clock_barrier hI hS hθ0 hθc hθ hF c B
  have hr0 := one_le_rr (S 0)
  have q0 := q_nonneg (D := D) (S 0)
  set A := rr (S 0) with hA
  set C := |S 0 iu| + 2 * D.q (S 0) + 1 with hC
  have hC0 : 0 < C := by positivity
  have hA0 : 0 < A := by linarith
  have egr : ∀ S, gen D.drift 0 (fun S : St J => rr S - 1) S
      = 2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) := by
    intro S
    have := gen_add (b := D.drift) (s := 0) (PB_rr (J := J)).1 (contDiff_const (c := (-1 : ℝ))) S
    rw [gen_const, add_zero, flow_r] at this
    simpa [sub_eq_add_neg] using this
  have dr1 : ContDiff ℝ 2 fun S : St J => rr S - 1 := (PB_rr (J := J)).1.sub contDiff_const
  -- `r - 1 ≤ A e^{3θ}`
  have k1 := bar dr1 (-3) A (by linarith) fun t ht he => by
    have hp : 0 < rr (S t) - 1 := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Real.exp_pos (-3 * θ t)).le
      linarith
    have hrl := one_le_rl (D := D) (S t)
    rw [egr]
    have hR := Rf_le_one (S t iy)
    have : 2 * (rr (S t) ^ D.l * Rf (S t iy)) * (rr (S t) - 1)
        + -3 * rr (S t) ^ D.l * (rr (S t) - 1)
        = -((3 - 2 * Rf (S t iy)) * (rr (S t) ^ D.l * (rr (S t) - 1))) := by ring
    rw [this, neg_lt_zero]
    exact mul_pos (by linarith) (by positivity)
  -- `2q ≤ C e^{-9θ}` and `u + 2q ≤ C e^{-9θ}`
  have dq : ContDiff ℝ 2 fun S : St J => (2 : ℝ) • D.q S := contDiff_q.const_smul _
  have e1 : ∀ S, gen D.drift 0 (fun S : St J => (2 : ℝ) • D.q S) S
      ≤ -2 * (D.Ga S + 10 * rr S ^ D.l) * D.q S := by
    intro S; rw [gen_const_smul contDiff_q, smul_eq_mul]
    have := flow_q hl S; linarith
  have k2 := bar dq 9 C (by rw [smul_eq_mul]; linarith [abs_nonneg (S 0 iu)]) fun t ht he => by
    have hrl := one_le_rl (D := D) (S t)
    have hG := one_le_Ga' (D := D) (S t)
    rw [smul_eq_mul] at he ⊢
    have hq : 0 < D.q (S t) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Real.exp_pos (9 * θ t)).le
      linarith
    have h3 := e1 (S t)
    have h4 : 0 < D.Ga (S t) * D.q (S t) := by positivity
    have h5 : 0 < rr (S t) ^ D.l * D.q (S t) := by positivity
    linarith
  have k3 := bar ((contDiff_coord iu).add dq) 9 C (by
    rw [smul_eq_mul]; linarith [le_abs_self (S 0 iu)]) fun t ht he => by
    have h2 := k2 t ht
    rw [smul_eq_mul] at he h2 ⊢
    have hE := Real.exp_pos (9 * θ t)
    have hu : 0 ≤ S t iu := by
      have : 0 ≤ S t iu * Real.exp (9 * θ t) := by linarith
      exact nonneg_of_mul_nonneg_left this hE
    have hs : 0 < S t iu + 2 * D.q (S t) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hE.le
      linarith
    have hrl := one_le_rl (D := D) (S t)
    have hK := ten_rl_le hl (S t)
    rw [gen_add (contDiff_coord _) dq, gen_coord, drift_iu]
    have h3 := e1 (S t)
    have e4 : D.K (S t) * (2 * D.Ga (S t) * S t iZ ^ 2 - S t iu)
        = 2 * D.Ga (S t) * D.q (S t) - D.K (S t) * S t iu := by unfold Par.q; ring
    rw [e4]
    have h5 := mul_le_mul_of_nonneg_right hK hu
    have h6 : 0 < rr (S t) ^ D.l * (S t iu + 2 * D.q (S t)) := by positivity
    linarith
  -- the second test fails once `θ ≥ θ₀`
  set θ₀ := 8 * A ^ 2 * C / 3 with hθ₀
  have hf : ∀ t ∈ I, θ₀ ≤ θ t → D.f (S t) ≤ 1 / 26 := by
    intro t ht hθt'
    apply f_le_of_u
    have a := k3 t ht
    have b := k1 t ht
    have qt := q_nonneg (D := D) (S t)
    rw [smul_eq_mul] at a
    have hE := Real.exp_pos (3 * θ t)
    have hE1 : 1 ≤ Real.exp (3 * θ t) := Real.one_le_exp (by
      have : 0 < θ₀ := by positivity
      linarith)
    have hr : rr (S t) ≤ 2 * A * Real.exp (3 * θ t) := by
      have e : Real.exp (-3 * θ t) * Real.exp (3 * θ t) = 1 := by rw [← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_right b hE.le
      rw [mul_assoc, e, mul_one] at this
      nlinarith
    have hu : S t iu * Real.exp (9 * θ t) ≤ C := by
      have : 0 ≤ 2 * D.q (S t) * Real.exp (9 * θ t) := by positivity
      linarith
    have hrp := rr_pos (S t)
    have h3 : Real.exp (-(3 * θ t)) ≤ 1 / (8 * A ^ 2 * C) := by
      refine (Real.exp_le_exp.2 (by rw [hθ₀] at hθt'; linarith)).trans
        (exp_neg_le (by positivity : 0 < 8 * A ^ 2 * C))
    rcases le_total (S t iu) 0 with hn | hp
    · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (rr (S t))) hn; linarith
    · calc rr (S t) ^ 2 * S t iu ≤ (2 * A * Real.exp (3 * θ t)) ^ 2 * S t iu := by gcongr
        _ = 4 * A ^ 2 * (S t iu * Real.exp (9 * θ t)) * Real.exp (-(3 * θ t)) := by
            have : Real.exp (3 * θ t) ^ 2 = Real.exp (9 * θ t) * Real.exp (-(3 * θ t)) := by
              rw [← Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring_nf
            rw [mul_pow, this]; ring
        _ ≤ 4 * A ^ 2 * C * (1 / (8 * A ^ 2 * C)) := by gcongr
        _ = 1 / 2 := by field_simp; norm_num
  -- `y ≤ 1/4` once `θ ≥ θ₁`
  set Y0 := |S 0 iy| + 2 with hY0
  have hY00 : 0 < Y0 := by positivity
  have cB : ∀ B t : ℝ, HasDerivAt (fun _ : ℝ => B) 0 t := fun B t => hasDerivAt_const t B
  obtain ⟨c, d⟩ := hS.comp (contDiff_coord iy)
  have by1 := barrier hI le_rfl c d (cB Y0) (by linarith [le_abs_self (S 0 iy)])
    fun t _ _ he => by
      rw [gen_coord, flow_y, he]
      have := one_le_YH (D := D) (S t); have := (f_mem D (S t)).2
      nlinarith [abs_nonneg (S 0 iy)]
  have ey : ∀ S, gen D.drift 0 (fun S : St J => S iy - 1 / 26) S = D.drift S iy := by
    intro S
    have := gen_add (b := D.drift) (s := 0) (contDiff_coord iy) (contDiff_const (c := -(1 / 26))) S
    rw [gen_const, add_zero, gen_coord] at this
    simpa [sub_eq_add_neg] using this
  have k4 := bar ((contDiff_coord iy).sub (contDiff_const (c := 1 / 26))) (1 / 2)
    (Y0 * Real.exp (1 / 2 * θ₀)) (by
      have : 1 ≤ Real.exp (1 / 2 * θ₀) := Real.one_le_exp (by positivity)
      have := mul_le_mul_of_nonneg_left this hY00.le
      linarith [le_abs_self (S 0 iy)]) fun t ht he => by
      have hB : 0 < Y0 * Real.exp (1 / 2 * θ₀) := by positivity
      have hE := Real.exp_pos (1 / 2 * θ t)
      have hp : 0 < S t iy - 1 / 26 := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hE.le
        linarith
      have hθ' : θ₀ ≤ θ t := by
        by_contra hc
        have h2 : Real.exp (1 / 2 * θ t) < Real.exp (1 / 2 * θ₀) :=
          Real.exp_lt_exp.2 (by linarith)
        have h3 := by1 t ht (hI.1 ht)
        have : (S t iy - 1 / 26) * Real.exp (1 / 2 * θ t) < Y0 * Real.exp (1 / 2 * θ₀) :=
          mul_lt_mul' (by linarith) h2 hE.le hY00
        linarith
      have h4 := hf t ht hθ'
      have h5 := YH_ge_rl hl (S t)
      have h6 := one_le_rl (D := D) (S t)
      rw [ey, flow_y]
      have h7 : D.Y (S t) * D.H0 (S t) * (D.f (S t) - S t iy)
          ≤ -(rr (S t) ^ D.l * (S t iy - 1 / 26)) := by
        have := mul_le_mul_of_nonneg_right h5 hp.le
        have := mul_le_mul_of_nonneg_left (by linarith : D.f (S t) - S t iy ≤ -(S t iy - 1 / 26))
          (by linarith : 0 ≤ D.Y (S t) * D.H0 (S t))
        linarith
      have h8 : 0 < rr (S t) ^ D.l * (S t iy - 1 / 26) := by positivity
      linarith
  set θ₁ := θ₀ + 2 * (5 * Y0) with hθ₁
  have hy : ∀ t ∈ I, θ₁ ≤ θ t → S t iy ≤ 1 / 4 := by
    intro t ht h
    have hE := Real.exp_pos (1 / 2 * θ t)
    have a := k4 t ht
    have b : Y0 * Real.exp (1 / 2 * θ₀) ≤ 1 / 5 * Real.exp (1 / 2 * θ t) := by
      have h1 : Real.exp (1 / 2 * θ₀) = Real.exp (1 / 2 * (θ₀ - θ t)) * Real.exp (1 / 2 * θ t) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (1 / 2 * (θ₀ - θ t)) ≤ 1 / (5 * Y0) :=
        (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le (by positivity : 0 < 5 * Y0))
      rw [h1, ← mul_assoc]
      gcongr
      calc _ ≤ Y0 * (1 / (5 * Y0)) := by gcongr
        _ = _ := by field_simp
    have := le_of_mul_le_mul_right (a.trans b) hE
    linarith
  -- `r` is bounded
  obtain ⟨c, d⟩ := hS.comp dr1
  have k5 := barrier hI le_rfl c d (cB (A * Real.exp (3 * θ₁) + 1)) (by
      have : 0 < A * Real.exp (3 * θ₁) := by positivity
      have : 1 ≤ Real.exp (3 * θ₁) := Real.one_le_exp (by positivity)
      nlinarith) fun t ht _ he => by
    have hE := Real.exp_pos (3 * θ t)
    have hb : rr (S t) - 1 ≤ A * Real.exp (3 * θ t) := by
      have e : Real.exp (-3 * θ t) * Real.exp (3 * θ t) = 1 := by rw [← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_right (k1 t ht) hE.le
      rwa [mul_assoc, e, mul_one] at this
    have hθ' : θ₁ ≤ θ t := by
      by_contra hc
      have h2 : Real.exp (3 * θ t) ≤ Real.exp (3 * θ₁) := Real.exp_le_exp.2 (by linarith)
      have := mul_le_mul_of_nonneg_left h2 hA0.le
      linarith
    have h1 := hy t ht hθ'
    have hR : Rf (S t iy) ≤ -1 := by unfold Rf; nlinarith
    have hp : 0 < rr (S t) - 1 := by
      have : 0 < A * Real.exp (3 * θ₁) := by positivity
      linarith
    rw [egr]
    have hrl := one_le_rl (D := D) (S t)
    have : 0 < rr (S t) ^ D.l * (rr (S t) - 1) := by positivity
    nlinarith
  refine ⟨A * Real.exp (3 * θ₁) + 1 + 1, θ₁, by positivity,
    fun t ht => by linarith [k5 t ht (hI.1 ht)], fun t ht h => hy t ht (h.trans (hθt t ht)),
    fun t ht => ?_⟩
  have hE := Real.exp_pos (9 * θ t)
  have h9 : Real.exp (-(9 * θ t)) ≤ Real.exp (-9 * t) :=
    Real.exp_le_exp.2 (by linarith [hθt t ht])
  have conv : ∀ x, x * Real.exp (9 * θ t) ≤ C → x ≤ C * Real.exp (-9 * t) := by
    intro x hx
    have e : Real.exp (9 * θ t) * Real.exp (-(9 * θ t)) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(9 * θ t))).le
    rw [mul_assoc, e, mul_one] at this
    exact this.trans (by gcongr)
  exact ⟨conv _ (k2 t ht), conv _ (k3 t ht)⟩

include h0 h1

/-- Solutions stay bounded. -/
theorem ode_bounded (hR : ∀ t ∈ I, ∃ t', t < t' ∧ t' ∈ I) : ∃ R, ∀ t ∈ I, ‖S t‖ ^ 2 ≤ R := by
  obtain ⟨ρ, -, hρ0, hr, -, hU⟩ := ode_core hl hI hS hR
  have cB : ∀ B t : ℝ, HasDerivAt (fun _ : ℝ => B) 0 t := fun B t => hasDerivAt_const t B
  -- `Z²`
  obtain ⟨c, d⟩ := hS.comp ((contDiff_coord iZ).pow 2)
  have bZ := barrier hI le_rfl c d (cB (S 0 iZ ^ 2 + 1)) (by linarith) fun t _ _ he => by
    rw [gen_sq, drift_iZ]
    have := one_le_Ga' (D := D) (S t)
    nlinarith [sq_nonneg (S 0 iZ)]
  -- `u`
  obtain ⟨c, d⟩ := hS.comp (contDiff_coord iu).neg
  have eneg : ∀ (i : Idx J) S, gen D.drift 0 (fun S : St J => -S i) S = -(D.drift S i) := by
    intro i S
    have := gen_const_smul (b := D.drift) (s := 0) (contDiff_coord i) (-1) S
    rw [gen_coord] at this; simpa using this
  have bu := barrier hI le_rfl c d (cB (|S 0 iu| + 1)) (by linarith [neg_le_abs (S 0 iu)])
    fun t _ _ he => by
      rw [eneg, drift_iu]
      have hK := one_le_K (D := D) (S t)
      have hG := one_le_Ga' (D := D) (S t)
      have : 0 ≤ 2 * D.Ga (S t) * S t iZ ^ 2 := by positivity
      have h2 : S t iu < 0 := by linarith [abs_nonneg (S 0 iu)]
      nlinarith
  have bu' : ∀ t ∈ I, S t iu ≤ |S 0 iu| + 2 * D.q (S 0) + 1 := fun t ht => by
    have a := (hU t ht).2
    have q0 := q_nonneg (D := D) (S 0)
    have q1 := q_nonneg (D := D) (S t)
    have : Real.exp (-9 * t) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0:ℝ) ≤ t := hI.1 ht
      linarith)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |S 0 iu| + 2 * D.q (S 0) + 1)
    linarith
  -- `y`
  obtain ⟨c, d⟩ := hS.comp (contDiff_coord iy)
  have by1 := barrier hI le_rfl c d (cB (|S 0 iy| + 2)) (by linarith [le_abs_self (S 0 iy)])
    fun t _ _ he => by
      rw [gen_coord, flow_y, he]
      have := one_le_YH (D := D) (S t); have := (f_mem D (S t)).2
      nlinarith [abs_nonneg (S 0 iy)]
  obtain ⟨c, d⟩ := hS.comp (contDiff_coord iy).neg
  have by2 := barrier hI le_rfl c d (cB (|S 0 iy| + 2)) (by linarith [neg_le_abs (S 0 iy)])
    fun t _ _ he => by
      have he' : S t iy = -(|S 0 iy| + 2) := by linarith
      rw [eneg, flow_y, he']
      have := one_le_YH (D := D) (S t); have := (f_mem D (S t)).1
      nlinarith [abs_nonneg (S 0 iy)]
  -- `z`
  set G := (D.c0 : ℝ) * ρ * ρ with hG
  have hG0 : 0 ≤ G := by positivity
  have hγ : ∀ t ∈ I, ‖gam D.c0 (S t)‖ ≤ G := fun t ht => by
    refine (norm_gam_small h0 (S t)).trans ?_
    have := one_le_rr (S t); have := hr t ht
    rw [hG]; gcongr; linarith
  have bz : ∀ j, ∀ t ∈ I, ‖zc j (S t)‖ ^ 2 ≤ ‖zc j (S 0)‖ ^ 2 + (G + 1) ^ 2 := by
    intro j
    obtain ⟨c, d⟩ := hS.comp (((contDiff_coord (iz j 0)).pow 2).add ((contDiff_coord (iz j 1)).pow 2))
    have := barrier hI le_rfl c d (cB (‖zc j (S 0)‖ ^ 2 + (G + 1) ^ 2))
      (by rw [norm_zc_sq]; nlinarith [sq_nonneg (G + 1)]) fun t ht _ he => by
        have hz := flow_z h0 h1 j (S t)
        rw [← norm_zc_sq] at he
        have hR : 0 < D.rate (S t) := lt_of_lt_of_le (pow_pos (rr_pos _) _) (le_rate D h0 _)
        have a1 : G < ‖zc j (S t)‖ := by
          by_contra hc; push_neg at hc
          have := norm_nonneg (zc j (S t))
          nlinarith [sq_nonneg ‖zc j (S 0)‖]
        have a2 : ‖zc j (S t)‖ * ‖gam D.c0 (S t)‖ ≤ ‖zc j (S t)‖ * G := by gcongr; exact hγ t ht
        have a3 : ‖zc j (S t)‖ * G - ‖zc j (S t)‖ ^ 2 < 0 := by nlinarith
        refine hz.trans_lt ?_
        have : ‖zc j (S t)‖ * ‖gam D.c0 (S t)‖ - ‖zc j (S t)‖ ^ 2 < 0 := by linarith
        exact mul_neg_of_pos_of_neg (by positivity) this
    intro t ht; rw [norm_zc_sq]; exact this t ht (hI.1 ht)
  refine ⟨ρ + ∑ j, (‖zc j (S 0)‖ ^ 2 + (G + 1) ^ 2) + (S 0 iZ ^ 2 + 1)
    + (|S 0 iu| + 2 * D.q (S 0) + 1) ^ 2 + (|S 0 iy| + 2) ^ 2, fun t ht => ?_⟩
  rw [norm_sq_split]
  have t0 : (0 : ℝ) ≤ t := hI.1 ht
  have q0 := q_nonneg (D := D) (S 0)
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => bz j t ht
  have s2 := bZ t ht t0
  have s3 : S t iu ^ 2 ≤ (|S 0 iu| + 2 * D.q (S 0) + 1) ^ 2 :=
    sq_le_sq' (by linarith [bu t ht t0]) (bu' t ht)
  have s4 : S t iy ^ 2 ≤ (|S 0 iy| + 2) ^ 2 := sq_le_sq' (by linarith [by2 t ht t0]) (by1 t ht t0)
  linarith [hr t ht]

end

/-- `limsup φ ≤ 0` when `φ' ≤ -c φ` where `φ > 0`, for large times. -/
lemma decay_ev {φ φ' : ℝ → ℝ} {c : ℝ} (hc0 : 0 < c) (hc : ContinuousOn φ (Ici 0))
    (hφ : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt φ (φ' t) (Ici t) t)
    (h : ∀ᶠ t in atTop, 0 < φ t → φ' t ≤ -c * φ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, φ t ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  set a' := max a 0
  have hI : Start (Ici (0:ℝ)) := ⟨subset_rfl, fun t _ x hx => hx.1⟩
  have k := decay hI (le_max_right a 0) hc0 hc hφ fun t _ hat => ha t ((le_max_left _ _).trans hat)
  have hlim : Tendsto (fun t => (|φ a'| + 1) * Real.exp (-(c / 2) * (t - a'))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (|φ a'| + 1) * 0 by ring]
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_atTop_add_const_right _ _ tendsto_id)
  filter_upwards [eventually_ge_atTop a', hlim.eventually (gt_mem_nhds hε)] with t ht h2
  exact (k t ((le_max_right a 0).trans ht) ht).trans h2.le

/-- **Convergence** of every global solution to the origin. -/
theorem ode_tendsto (hl : D.Fast) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) {S : ℝ → St J}
    (hS : Sol D.drift (Ici 0) S) : Tendsto S atTop (𝓝 0) := by
  have hI : Start (Ici (0:ℝ)) := ⟨subset_rfl, fun t _ x hx => hx.1⟩
  obtain ⟨-, T, -, -, hyT, hU⟩ := ode_core hl hI hS fun t (ht : 0 ≤ t) =>
    ⟨t + 1, by linarith, by show (0 : ℝ) ≤ t + 1; linarith⟩
  set C := |S 0 iu| + 2 * D.q (S 0) + 1 with hC
  have q0 := q_nonneg (D := D) (S 0)
  have hC0 : 0 < C := by positivity
  have hexp : ∀ {A c : ℝ}, 0 < c → Tendsto (fun t => A * Real.exp (-c * t)) atTop (𝓝 0) := by
    intro A c hc
    rw [show (0 : ℝ) = A * 0 by ring]
    exact Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id))
  have esub : ∀ (i : Idx J) (c : ℝ) S, gen D.drift 0 (fun S : St J => S i - c) S = D.drift S i := by
    intro i c S
    have := gen_add (b := D.drift) (s := 0) (contDiff_coord i) (contDiff_const (c := -c)) S
    rw [gen_const, add_zero, gen_coord] at this
    simpa [sub_eq_add_neg] using this
  have eneg : ∀ (i : Idx J) S, gen D.drift 0 (fun S : St J => -S i) S = -(D.drift S i) := by
    intro i S
    have := gen_const_smul (b := D.drift) (s := 0) (contDiff_coord i) (-1) S
    rw [gen_coord] at this; simpa using this
  -- general fact for `y`: it decays below any eventual bound of `f`
  have evy : ∀ c, (∀ᶠ t in atTop, D.f (S t) ≤ c) → ∀ ε > 0, ∀ᶠ t in atTop, S t iy ≤ c + ε := by
    intro c hc ε hε
    obtain ⟨c1, d1⟩ := hS.comp ((contDiff_coord iy).sub (contDiff_const (c := c)))
    have := decay_ev one_pos c1 d1 (by
      filter_upwards [hc] with t ht hpos
      rw [esub, flow_y]
      have := one_le_YH (D := D) (S t)
      nlinarith) hε
    filter_upwards [this] with t ht; linarith
  have ev2 : ∀ᶠ t in atTop, S t iy ≤ 1 / 4 := by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T] with t h1 h2 using hyT t h1 h2
  have ev3 : ∀ ε > 0, ∀ᶠ t in atTop, rr (S t) - 1 ≤ ε := by
    intro ε hε
    obtain ⟨c1, d1⟩ := hS.comp ((PB_rr (J := J)).1.sub (contDiff_const (c := (1 : ℝ))))
    refine decay_ev one_pos c1 d1 ?_ hε
    filter_upwards [ev2] with t ht hpos
    have := gen_add (b := D.drift) (s := 0) (PB_rr (J := J)).1 (contDiff_const (c := (-1 : ℝ))) (S t)
    rw [gen_const, add_zero, flow_r] at this
    simp only [← sub_eq_add_neg] at this
    rw [this]
    have hR : Rf (S t iy) ≤ -1 := by unfold Rf; nlinarith
    have hrl := one_le_rl (D := D) (S t)
    have : rr (S t) - 1 ≤ rr (S t) ^ D.l * (rr (S t) - 1) := le_mul_of_one_le_left hpos.le hrl
    have : 0 < rr (S t) ^ D.l * (rr (S t) - 1) := by positivity
    nlinarith
  have ev4 : ∀ ε > 0, ∀ᶠ t in atTop, S t iy ^ 2 ≤ ε := by
    intro ε hε
    set η := min 1 (ε / 2) with hη
    have hη0 : 0 < η := lt_min one_pos (by linarith)
    have k1 := evy (η / 2) (by
      filter_upwards [ev3 (η / 2) (by linarith)] with t ht; exact (f_le (S t)).trans ht)
      (η / 2) (by linarith)
    obtain ⟨c1, d1⟩ := hS.comp (contDiff_coord iy).neg
    have k2 := decay_ev one_pos c1 d1 (by
      filter_upwards with t hpos
      rw [eneg, flow_y]
      have := one_le_YH (D := D) (S t); have := (f_mem D (S t)).1
      nlinarith) hη0
    filter_upwards [k1, k2] with t a b
    have h2 : S t iy ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h3 : η ^ 2 ≤ η * 1 := by rw [pow_two]; gcongr; exact min_le_left _ _
    have h4 : η ≤ ε / 2 := min_le_right _ _
    linarith
  have ev5 : ∀ ε > 0, ∀ j, ∀ᶠ t in atTop, ‖zc j (S t)‖ ^ 2 ≤ ε := by
    intro ε hε j
    set η := min 1 (ε / 8) with hη
    have hη0 : 0 < η := lt_min one_pos (by linarith)
    have hc0 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
    have hγ : ∀ᶠ t in atTop, ‖gam D.c0 (S t)‖ ≤ η := by
      filter_upwards [ev3 1 one_pos, ev3 (η / (2 * D.c0)) (by positivity)] with t a b
      refine (norm_gam_small h0 (S t)).trans ?_
      have := one_le_rr (S t)
      calc (D.c0 : ℝ) * rr (S t) * (rr (S t) - 1) ≤ D.c0 * 2 * (η / (2 * D.c0)) := by
            gcongr; linarith
        _ = η := by field_simp
    obtain ⟨c1, d1⟩ := hS.comp ((((contDiff_coord (iz j 0)).pow 2).add
      ((contDiff_coord (iz j 1)).pow 2)).sub (contDiff_const (c := 4 * η ^ 2)))
    have k := decay_ev one_pos c1 d1 (by
      filter_upwards [hγ] with t ht hpos
      have := gen_add (b := D.drift) (s := 0) (((contDiff_coord (J := J) (iz j 0)).pow 2).add
        ((contDiff_coord (iz j 1)).pow 2)) (contDiff_const (c := -(4 * η ^ 2))) (S t)
      rw [gen_const, add_zero] at this
      simp only [← sub_eq_add_neg] at this
      rw [this]
      refine (flow_z h0 h1 j (S t)).trans ?_
      rw [← norm_zc_sq] at hpos ⊢
      set n := ‖zc j (S t)‖ with hn
      have hn0 : 0 ≤ n := norm_nonneg _
      have hn2 : 2 * η ≤ n := by by_contra hc; push_neg at hc; nlinarith
      have hR : 1 ≤ D.rate (S t) := (one_le_pow₀ (one_le_rr _)).trans (le_rate D h0 _)
      have a1 : n * ‖gam D.c0 (S t)‖ - n ^ 2 ≤ -(n ^ 2 / 2) := by
        have : n * ‖gam D.c0 (S t)‖ ≤ n * (n / 2) := by gcongr; linarith
        nlinarith
      calc 2 * D.rate (S t) * (n * ‖gam D.c0 (S t)‖ - n ^ 2)
          ≤ 2 * D.rate (S t) * (-(n ^ 2 / 2)) := by gcongr
        _ ≤ -1 * (n ^ 2 - 4 * η ^ 2) := by nlinarith [sq_nonneg n, sq_nonneg η])
      (by linarith : (0:ℝ) < ε / 2)
    filter_upwards [k] with t ht
    rw [← norm_zc_sq] at ht
    have h3 : η ^ 2 ≤ η * 1 := by rw [pow_two]; gcongr; exact min_le_left _ _
    have h4 : η ≤ ε / 8 := min_le_right _ _
    linarith
  have evC : ∀ ε > 0, ∀ᶠ t in atTop, C * Real.exp (-9 * t) ≤ ε := fun ε hε =>
    ((hexp (by norm_num : (0:ℝ) < 9)).eventually (gt_mem_nhds hε)).mono fun t ht => ht.le
  have ev6 : ∀ ε > 0, ∀ᶠ t in atTop, S t iZ ^ 2 ≤ ε := by
    intro ε hε
    filter_upwards [eventually_ge_atTop 0, evC ε hε] with t ht h2
    have a := (hU t ht).1
    have hK := one_le_K (D := D) (S t)
    have : S t iZ ^ 2 ≤ D.q (S t) := by unfold Par.q; nlinarith [sq_nonneg (S t iZ)]
    nlinarith [sq_nonneg (S t iZ)]
  have ev7 : ∀ ε > 0, ∀ᶠ t in atTop, S t iu ^ 2 ≤ ε := by
    intro ε hε
    set η := min 1 ε with hη
    have hη0 : 0 < η := lt_min one_pos hε
    obtain ⟨c1, d1⟩ := hS.comp (contDiff_coord iu).neg
    have k2 := decay_ev one_pos c1 d1 (by
      filter_upwards with t hpos
      rw [eneg, drift_iu]
      have hK := one_le_K (D := D) (S t)
      have hG := one_le_Ga' (D := D) (S t)
      have h3 : 0 ≤ D.K (S t) * (2 * D.Ga (S t) * S t iZ ^ 2) := by positivity
      nlinarith) hη0
    filter_upwards [eventually_ge_atTop 0, evC η hη0, k2] with t ht a b
    have h1 := (hU t ht).2
    have qt := q_nonneg (D := D) (S t)
    have h2 : S t iu ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h3 : η ^ 2 ≤ η * 1 := by rw [pow_two]; gcongr; exact min_le_left _ _
    have h4 : η ≤ ε := min_le_right _ _
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  set k : ℝ := (Fintype.card J : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set μ := ε ^ 2 / (2 * (k + 4)) with hμ
  have hμ0 : 0 < μ := by positivity
  have hall : ∀ᶠ t in atTop, ∀ j, ‖zc j (S t)‖ ^ 2 ≤ μ := eventually_all.2 fun j => ev5 μ hμ0 j
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((ev3 μ hμ0).and (hall.and
    ((ev6 μ hμ0).and ((ev7 μ hμ0).and (ev4 μ hμ0)))))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hT t ht.le
  rw [dist_zero_right, norm_norm]
  have h2 : ‖S t‖ ^ 2 ≤ (k + 4) * μ := by
    rw [norm_sq_split]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => a2 j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have h3 : (k + 4) * μ = ε ^ 2 / 2 := by rw [hμ]; field_simp
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith)

end NoiseWindows
