import NoiseWindows.Radial
import NoiseWindows.AlongQ
import NoiseWindows.PenSensor

/-! # The equation without noise: differential inequalities and a priori bounds -/

noncomputable section

namespace NoiseWindows

open Complex St Set Filter Topology MeasureTheory

/-- `S` solves `S' = b(S)` on `[0,T)`; `T = ∞` is allowed by taking `I = [0,∞)`. -/
structure Sol {ι : Type*} [Fintype ι] (b : Eu ι → Eu ι) (I : Set ℝ) (S : ℝ → Eu ι) : Prop where
  cont : ContinuousOn S I
  deriv : ∀ t ∈ I, HasDerivWithinAt S (b (S t)) (Ici t) t

/-- An interval that starts at `0`. -/
def Start (I : Set ℝ) : Prop := I ⊆ Ici 0 ∧ ∀ t ∈ I, Icc 0 t ⊆ I

/-- The integral of a continuous function on an interval without a last point. -/
lemma integral_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {φ : ℝ → V} {I : Set ℝ} (hI : Start I) (hR : ∀ t ∈ I, ∃ t', t < t' ∧ t' ∈ I)
    (hc : ContinuousOn φ I) : ContinuousOn (fun s => ∫ u in (0)..s, φ u) I ∧
      ∀ t ∈ I, HasDerivWithinAt (fun s => ∫ u in (0)..s, φ u) (φ t) (Ici t) t := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨t', htt', ht'⟩ := hR t ht <;>
    have h0t : 0 ≤ t := hI.1 ht <;>
    have hcb : ContinuousOn φ (Icc 0 t') := hc.mono (hI.2 t' ht')
  · have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t') (f := φ)
      (μ := volume) (by rw [uIcc_of_le (h0t.trans htt'.le)]; exact hcb.integrableOn_Icc)
    rw [uIcc_of_le (h0t.trans htt'.le)] at h
    refine (h t ⟨h0t, htt'.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htt')] with x h1 h2
    exact ⟨hI.1 h1, h2.le⟩
  · have hmem : Icc t t' ∈ 𝓝[≥] t := Icc_mem_nhdsGE htt'
    have hsub2 : Icc t t' ⊆ Icc 0 t' := Icc_subset_Icc_left h0t
    have hcw : ContinuousWithinAt φ (Ici t) t :=
      ((hcb.mono hsub2) t ⟨le_rfl, htt'.le⟩).mono_of_mem_nhdsWithin hmem
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
      ((hcb.mono (Icc_subset_Icc_right htt'.le)).intervalIntegrable_of_Icc h0t)
      ⟨Icc t t', nhdsWithin_mono t Ioi_subset_Ici_self hmem,
        (hcb.mono hsub2).aestronglyMeasurable measurableSet_Icc⟩ (hcw.mono Ioi_subset_Ici_self)

section barrier

/-- A strict barrier is not crossed. -/
lemma barrier {φ φ' B B' : ℝ → ℝ} {I : Set ℝ} (hI : Start I) {a : ℝ} (ha : 0 ≤ a)
    (hc : ContinuousOn φ I) (hφ : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) (Ici t) t)
    (hB : ∀ t, HasDerivAt B (B' t) t) (h0 : φ a ≤ B a)
    (h : ∀ t ∈ I, a ≤ t → φ t = B t → φ' t < B' t) : ∀ t ∈ I, a ≤ t → φ t ≤ B t := by
  intro t ht hat
  have hsub : Icc a t ⊆ I := (Icc_subset_Icc_left ha).trans (hI.2 t ht)
  refine image_le_of_deriv_right_lt_deriv_boundary' (hc.mono hsub)
    (fun x hx => hφ x (hsub (Ico_subset_Icc_self hx))) h0
    (fun x _ => (hB x).continuousAt.continuousWithinAt)
    (fun x _ => (hB x).hasDerivWithinAt) (fun x hx => h x (hsub (Ico_subset_Icc_self hx)) hx.1)
    ⟨hat, le_rfl⟩

lemma hasDerivAt_expB (A c a t : ℝ) :
    HasDerivAt (fun t => A * Real.exp (-c * (t - a))) (-c * (A * Real.exp (-c * (t - a)))) t := by
  have h : HasDerivAt (fun t : ℝ => -c * (t - a)) (-c) t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul (-c)
  exact (h.exp.const_mul A).congr_deriv (by ring)

/-- If `φ' ≤ -c φ` where `φ > 0`, then `φ` decays. -/
lemma decay {φ φ' : ℝ → ℝ} {I : Set ℝ} (hI : Start I) {a c : ℝ} (ha : 0 ≤ a) (hc0 : 0 < c)
    (hc : ContinuousOn φ I) (hφ : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) (Ici t) t)
    (h : ∀ t ∈ I, a ≤ t → 0 < φ t → φ' t ≤ -c * φ t) :
    ∀ t ∈ I, a ≤ t → φ t ≤ (|φ a| + 1) * Real.exp (-(c / 2) * (t - a)) := by
  refine barrier hI ha hc hφ (hasDerivAt_expB _ (c / 2) a) ?_ fun t ht hat he => ?_
  · simp; linarith [le_abs_self (φ a)]
  · have hB : 0 < (|φ a| + 1) * Real.exp (-(c / 2) * (t - a)) := by positivity
    have := h t ht hat (he ▸ hB)
    rw [← he] at hB ⊢
    nlinarith

end barrier

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

/-- Chain rule along a solution, written with the generator at `σ = 0`. -/
lemma Sol.comp {b : St J → St J} {I : Set ℝ} {S : ℝ → St J} (h : Sol b I S) {F : St J → ℝ}
    (hF : ContDiff ℝ 2 F) : ContinuousOn (fun t => F (S t)) I ∧
      ∀ t ∈ I, HasDerivWithinAt (fun t => F (S t)) (gen b 0 F (S t)) (Ici t) t := by
  refine ⟨hF.continuous.comp_continuousOn h.cont, fun t ht => ?_⟩
  have h1 := (diff_of hF (S t)).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
  have e : gen b 0 F (S t) = fderiv ℝ F (S t) (b (S t)) := by simp [gen]
  rw [e]; exact h1

/-- The rates of the filters are at least the radial rate `r^l`. -/
def Par.Fast (D : Par J) : Prop := D.l ≤ D.N2 ∧ D.l ≤ D.N3 ∧ D.l ≤ D.N4

section flow
variable (hl : D.Fast) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1)

lemma flow_r (S : St J) : gen D.drift 0 rr S = 2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) := by
  rw [gen_rr]; ring

omit [DecidableEq J] in
lemma one_le_rl (S : St J) : 1 ≤ rr S ^ D.l := one_le_pow₀ (one_le_rr S)

include hl in
lemma ten_rl_le (S : St J) : 10 * rr S ^ D.l ≤ D.K S := by
  have : rr S ^ D.l ≤ rr S ^ D.N2 := pow_le_pow_right₀ (one_le_rr S) hl.1
  unfold Par.K; linarith

include hl in
lemma Ga_ge_rl (S : St J) : (10 + 2 * D.N2) * rr S ^ D.l ≤ D.Ga S := by
  have : rr S ^ D.l ≤ rr S ^ D.N3 := pow_le_pow_right₀ (one_le_rr S) hl.2.1
  unfold Par.Ga; gcongr

include hl in
lemma YH_ge_rl (S : St J) : rr S ^ D.l ≤ D.Y S * D.H0 S := by
  have h : rr S ^ D.l ≤ rr S ^ D.N4 := pow_le_pow_right₀ (one_le_rr S) hl.2.2
  have := rr_pos S
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_H0 D S))

lemma one_le_K (S : St J) : 10 ≤ D.K S := by
  have : 1 ≤ rr S ^ D.N2 := one_le_pow₀ (one_le_rr S)
  unfold Par.K; linarith

lemma Ga_ge (S : St J) : 10 + 2 * D.N2 ≤ D.Ga S := by
  have : 1 ≤ rr S ^ D.N3 := one_le_pow₀ (one_le_rr S)
  have h : (0 : ℝ) ≤ D.N2 := Nat.cast_nonneg _
  unfold Par.Ga; nlinarith

lemma one_le_Ga' (S : St J) : 1 ≤ D.Ga S := by
  have := Ga_ge (D := D) S
  have h : (0 : ℝ) ≤ D.N2 := Nat.cast_nonneg _
  linarith

lemma one_le_YH (S : St J) : 1 ≤ D.Y S * D.H0 S :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_rr S)) (one_le_H0 D S)

lemma flow_y (S : St J) : D.drift S iy = D.Y S * D.H0 S * (D.f S - S iy) := by
  rw [drift_iy, ← H0_mul_f]; ring

/-- `q = K Z²`. -/
def Par.q (D : Par J) (S : St J) : ℝ := D.K S * S iZ ^ 2

omit [DecidableEq J] in
lemma q_nonneg (S : St J) : 0 ≤ D.q S := by
  have := rr_pos S; unfold Par.q Par.K; positivity

lemma contDiff_q : ContDiff ℝ 2 D.q := (PB_Kn D.N2).1.mul ((contDiff_coord iZ).pow 2)

lemma contDiff_K : ContDiff ℝ 2 D.K := (PB_Kn D.N2).1

include hl in
/-- `q' ≤ -(Γ + 10 r^l) q`. -/
lemma flow_q (S : St J) : gen D.drift 0 D.q S ≤ -(D.Ga S + 10 * rr S ^ D.l) * D.q S := by
  have hr := one_le_rr S
  have hK := one_le_K (D := D) S
  have hG := Ga_ge_rl hl S
  have hN : (0 : ℝ) ≤ D.N2 := Nat.cast_nonneg _
  have hrl := one_le_rl (D := D) S
  have gK : gen D.drift 0 (Kn D.N2) S ≤ 2 * D.N2 * rr S ^ D.l * D.K S := by
    have e : gen D.drift 0 (Kn (J := J) D.N2) S = 10 * (D.N2 * rr S ^ (D.N2 - 1) * gen D.drift 0 rr S) := by
      have d := (diff_of (PB_rr (J := J)).1 S).hasFDerivAt
      have h : HasFDerivAt (Kn (J := J) D.N2)
          ((10 : ℝ) • ((D.N2 * rr S ^ (D.N2 - 1)) • fderiv ℝ rr S)) S := by
        have h := (d.pow D.N2).const_mul (10 : ℝ)
        exact (show HasFDerivAt (fun S : St J => 10 * rr S ^ D.N2) _ S from h).congr_fderiv
          (by ext v; simp)
      have e2 : gen D.drift 0 (rr (J := J)) S = fderiv ℝ rr S (D.drift S) := by simp [gen]
      rw [e2]; simp only [gen, zero_div, zero_smul, add_zero]; rw [h.fderiv]; simp
    rw [e, flow_r]
    have hR := Rf_le_one (S iy)
    have a1 : 2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) ≤ 2 * rr S ^ D.l * rr S := by
      calc _ = 2 * rr S ^ D.l * (Rf (S iy) * (rr S - 1)) := by ring
        _ ≤ 2 * rr S ^ D.l * (1 * (rr S - 1)) := by gcongr
        _ ≤ _ := by gcongr; linarith
    rcases Nat.eq_zero_or_pos D.N2 with hz | hz
    · rw [hz]; simp
    · have e3 : rr S ^ (D.N2 - 1) * rr S = rr S ^ D.N2 := by rw [← pow_succ]; congr 1; omega
      calc _ ≤ 10 * (D.N2 * rr S ^ (D.N2 - 1) * (2 * rr S ^ D.l * rr S)) := by gcongr
        _ = 2 * D.N2 * rr S ^ D.l * (10 * (rr S ^ (D.N2 - 1) * rr S)) := by ring
        _ = _ := by rw [e3]; rfl
  have hs := gen_sensor D 0 S
  have hu : gen D.drift 0 (fun S => S iu + D.K S * S iZ ^ 2 - 0) S
      = D.drift S iu + gen D.drift 0 D.q S := by
    have e : (fun S : St J => S iu + D.K S * S iZ ^ 2 - 0) = fun S => S iu + D.q S := by
      funext S; simp [Par.q]
    rw [e, gen_add (contDiff_coord _) contDiff_q, gen_coord]
  rw [hu, drift_iu] at hs
  -- `gen q = -2 Γ K Z² + Z² gen K` at `σ = 0`, up to the Itô term which is absent
  have hq : gen D.drift 0 D.q S = -(2 * D.Ga S) * D.q S + S iZ ^ 2 * gen D.drift 0 (Kn D.N2) S := by
    have hK' : ContDiff ℝ 2 (Kn (J := J) D.N2) := (PB_Kn D.N2).1
    have hZ : ContDiff ℝ 2 fun S : St J => S iZ ^ 2 := (contDiff_coord _).pow 2
    have := gen_mul (b := D.drift) (s := 0) hK' hZ S
    have e : D.q = fun S : St J => Kn D.N2 S * S iZ ^ 2 := rfl
    rw [e, this, gen_sq, drift_iZ]
    ring
  rw [hq]
  have hZ : 0 ≤ S iZ ^ 2 := sq_nonneg _
  have a := mul_le_mul_of_nonneg_left gK hZ
  have e : S iZ ^ 2 * (2 * D.N2 * rr S ^ D.l * D.K S) = 2 * D.N2 * rr S ^ D.l * D.q S := by
    unfold Par.q; ring
  rw [e] at a
  have b := mul_le_mul_of_nonneg_right hG (q_nonneg (D := D) S)
  linarith

include h0 h1 in
/-- `(|z|²)' ≤ 2 ω κ (|z||γ| - |z|²)`. -/
lemma flow_z (j : J) (S : St J) : gen D.drift 0 (fun S => S (iz j 0) ^ 2 + S (iz j 1) ^ 2) S
    ≤ 2 * D.rate S * (‖zc j S‖ * ‖gam D.c0 S‖ - ‖zc j S‖ ^ 2) := by
  have hR : 0 < D.rate S := lt_of_lt_of_le (pow_pos (rr_pos S) _) (le_rate D h0 S)
  rw [gen_add ((contDiff_coord _).pow 2) ((contDiff_coord _).pow 2), gen_sq, gen_sq, drift_iz0,
    drift_iz1]
  have h := radial_z D h1 j S
  have h2 := (real_inner_le_norm (zc j S) (gam D.c0 S))
  calc _ = 2 * (S (iz j 0) * (D.bz j S).re + S (iz j 1) * (D.bz j S).im) := by ring
    _ = 2 * D.rate S * (inner ℝ (zc j S) (gam D.c0 S) - ‖zc j S‖ ^ 2) := by rw [h]; ring
    _ ≤ _ := by gcongr

omit [DecidableEq J] in
lemma norm_zc_sq (j : J) (S : St J) : ‖zc j S‖ ^ 2 = S (iz j 0) ^ 2 + S (iz j 1) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zc]; ring

include h0 in
omit [DecidableEq J] in
/-- `|γ| ≤ c₀ r (r-1)`. -/
lemma norm_gam_small (S : St J) : ‖gam D.c0 S‖ ≤ D.c0 * rr S * (rr S - 1) := by
  classical
  have h2 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  have hL := Lc_ge h2 S
  have hq : ‖(1 - vc D.c0 S)⁻¹‖ ≤ Lc D.c0 S := by
    have h1 : 1 - ‖vc D.c0 S‖ ≤ ‖1 - vc D.c0 S‖ := by
      have := norm_sub_norm_le (1 : ℂ) (vc D.c0 S); simpa using this
    have h3 := norm_vc_le h2 S
    rw [qc_eq h2] at h3
    have h4 : (Lc D.c0 S)⁻¹ ≤ ‖1 - vc D.c0 S‖ := by linarith
    have := inv_anti₀ (inv_pos.2 (by linarith)) h4
    rwa [inv_inv, ← norm_inv] at this
  have g01 := ginv_mem S
  have hg := gg_le_rr S
  have h1g := one_le_gg S
  have hz : ‖zeta S‖ ≤ rr S - 1 := by
    rw [norm_zeta]
    have : gg S * (gg S)⁻¹ = 1 := mul_inv_cancel₀ (gg_pos S).ne'
    nlinarith
  have hL2 : Lc D.c0 S ≤ D.c0 * rr S := by
    unfold Lc; gcongr; exact mul_le_of_le_one_right (rr_pos S).le g01.2
  rw [gam, norm_mul, mul_comm]
  have := one_le_rr S
  calc _ ≤ Lc D.c0 S * (rr S - 1) := mul_le_mul hq hz (norm_nonneg _) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hL2 (by linarith)

lemma f_le (S : St J) : D.f S ≤ rr S - 1 := by
  have g01 := ginv_mem S
  have h1 : ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ 1 :=
    Finset.prod_le_one (fun i _ => (factor_mem D i S).1.le) fun i _ => (factor_mem D i S).2
  have : gg S * (gg S)⁻¹ = 1 := mul_inv_cancel₀ (gg_pos S).ne'
  have hg := gg_le_rr S
  have h1g := one_le_gg S
  calc D.f S ≤ (1 - (gg S)⁻¹) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ _ := by nlinarith

/-- If `M² u ≤ 1/2` the second test fails and `f` is small. -/
lemma f_le_of_u {S : St J} (h : rr S ^ 2 * S iu ≤ 1 / 2) : D.f S ≤ 1 / 26 := by
  have g01 := ginv_mem S
  have hM : 1 ≤ 1 + lam D.j0 S := by linarith [lam_nonneg D.j0 S]
  have hMr : 1 + lam D.j0 S ≤ rr S := by
    refine (lam_le D.j0 S).trans (mul_le_of_le_one_right (rr_pos S).le g01.2)
  have hu : (1 + lam D.j0 S) ^ 2 * S iu ≤ 1 / 2 := by
    rcases le_total 0 (S iu) with hu | hu
    · refine le_trans ?_ h; gcongr
    · have : (1 + lam D.j0 S) ^ 2 * S iu ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu
      linarith
  have hQ : D.Q (.inl 1) S ≤ -1 / 2 := by
    change (1 + lam D.j0 S) * ((1 + lam D.j0 S) ^ 2 * S iu - 1) ≤ _
    nlinarith
  have hQ2 : 1 / 4 ≤ D.Q (.inl 1) S ^ 2 := by nlinarith
  have h3 : (1 + 100 * D.Q (.inl 1) S ^ 2)⁻¹ ≤ 1 / 26 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 : ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ ≤ (1 + 100 * D.Q (.inl 1) S ^ 2)⁻¹ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Sum.inl 1))]
    exact mul_le_of_le_one_right (factor_mem D _ S).1.le
      (Finset.prod_le_one (fun i _ => (factor_mem D i S).1.le) fun i _ => (factor_mem D i S).2)
  have p0 : 0 ≤ ∏ i, (1 + 100 * D.Q i S ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ => (factor_mem D i S).1.le
  unfold Par.f
  exact (mul_le_of_le_one_left p0 (by linarith)).trans (h4.trans h3)

end flow

end NoiseWindows
