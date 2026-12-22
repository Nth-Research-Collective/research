import LeeYang.Moments

/-! One spin in a strong real field: the law depends little on the field. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

variable {m : ℕ}

local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

/-- `H · t`. -/
noncomputable def hdot (H : ES m) (t : Sph m) : ℝ := ∑ j, H j * co t j

@[fun_prop]
theorem continuous_hdot (H : ES m) : Continuous fun t : Sph m => hdot H t := by unfold hdot; fun_prop

/-- Expectation of one spin in the field `H`. -/
noncomputable def gib (H : ES m) (g : Sph m → ℝ) : ℝ :=
  (∫ t, g t * Real.exp (hdot H t) ∂(sigma m)) / ∫ t, Real.exp (hdot H t) ∂(sigma m)

theorem integral_unit (F : Sph m → ℝ) :
    ∫ s : Unit → Sph m, F (s ()) ∂(Measure.pi fun _ => sigma m) = ∫ t, F t ∂(sigma m) := by
  have h := (measurePreserving_funUnique (sigma m) Unit).integral_comp
    (MeasurableEquiv.funUnique Unit (Sph m)).measurableEmbedding F
  exact h

theorem gib_eq (H : ES m) (g : Sph m → ℝ) :
    gib H g = gibbs (V := Unit) (fun _ _ => 0) (fun _ j => H j) fun s => g (s ()) := by
  have hE : ∀ s : Unit → Sph m, Er (fun _ _ => 0) (fun _ j => H j) s = hdot H (s ()) := by
    intro s; simp [Er, hdot]
  unfold gibbs gib
  simp only [hE]
  rw [integral_unit fun t => g t * Real.exp (hdot H t), integral_unit fun t => Real.exp (hdot H t)]

theorem gib_pos (H : ES m) : 0 < ∫ t, Real.exp (hdot H t) ∂(sigma m) := by
  have h := Zr_pos (V := Unit) (m := m) (fun _ _ => 0) fun _ j => H j
  have hE : ∀ s : Unit → Sph m, Er (fun _ _ => 0) (fun _ j => H j) s = hdot H (s ()) := by
    intro s; simp [Er, hdot]
  simp only [hE] at h
  rwa [integral_unit fun t => Real.exp (hdot H t)] at h

theorem gib_add (H : ES m) {f g : Sph m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    gib H (fun t => f t + g t) = gib H f + gib H g := by
  unfold gib
  rw [← add_div]; congr 1
  rw [← integral_add (sph_int (by fun_prop)) (sph_int (by fun_prop))]
  congr 1; funext t; ring

theorem gib_mul (H : ES m) (c : ℝ) (f : Sph m → ℝ) : gib H (fun t => c * f t) = c * gib H f := by
  unfold gib
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2; funext t; ring

theorem gib_const (H : ES m) (c : ℝ) : gib H (fun _ => c) = c := by
  unfold gib
  rw [integral_const_mul, mul_div_assoc, div_self (gib_pos H).ne', mul_one]

theorem gib_mono (H : ES m) {f g : Sph m → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, f t ≤ g t) :
    gib H f ≤ gib H g := by
  unfold gib
  refine div_le_div_of_nonneg_right (integral_mono (sph_int (by fun_prop)) (sph_int (by fun_prop))
    fun t => mul_le_mul_of_nonneg_right (h t) (Real.exp_pos _).le) (gib_pos H).le

theorem gib_abs (H : ES m) {f : Sph m → ℝ} (hf : Continuous f) : |gib H f| ≤ gib H fun t => |f t| := by
  rw [abs_le]
  constructor
  · have := gib_mono H (f := fun t => -1 * |f t|) (g := f) (by fun_prop) hf fun t => by
      have := neg_abs_le (f t); linarith
    rw [gib_mul] at this; linarith
  · exact gib_mono H hf (by fun_prop) fun t => le_abs_self _

/-- Variances in the field `t e₁`. -/
theorem var_axis {t : ℝ} (ht : 0 < t) :
    gibbs (V := Unit) (fun _ _ => 0) (unif m Unit t) (fun s => co (s ()) 0 ^ 2) -
      gibbs (V := Unit) (fun _ _ => 0) (unif m Unit t) (fun s => co (s ()) 0) ^ 2 ≤ 1 / t ∧
    ∀ i : Fin (m + 1),
      gibbs (V := Unit) (fun _ _ => 0) (unif m Unit t) (fun s => co (s ()) i.succ ^ 2) ≤ 1 / t := by
  set J : Unit → Unit → ℝ := fun _ _ => 0 with hJ
  have hJ0 : ∀ x y, 0 ≤ J x y := fun _ _ => le_rfl
  set F := Fl m J fun _ => 1 with hF
  obtain ⟨p, hp⟩ := Fl_limit (m := m) J hJ0 (fun _ => 1) fun _ => zero_le_one
  have hS : ∀ s : Unit → Sph m, Sc (fun _ => 1) s = co (s ()) 0 := fun s => by simp [Sc]
  have hmag : mag m J t = gibbs J (unif m Unit t) fun s => co (s ()) 0 := by simp [mag]
  have hle1 : mag m J t ≤ 1 := by
    rw [hmag]
    have h1 := gib_eq (m := m) (WithLp.toLp 2 fun j => if j = 0 then t else 0) fun t => co t 0
    have h2 := gib_mono (m := m) (WithLp.toLp 2 fun j => if j = 0 then t else 0) (f := fun t => co t 0)
      (g := fun _ => 1) (by fun_prop) (by fun_prop) fun t => by
        have := sph_coord t 0
        rw [cvec_co, Complex.norm_real, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this
    rw [gib_const, h1] at h2
    exact h2
  constructor
  · have h1 := chi_par_le (m := m) J hJ0 ht
    have h2 : HasDerivAt (logDeriv F) (iteratedDeriv 2 F t / F t - (deriv F t / F t) ^ 2) (t : ℂ) := by
      have a1 : HasDerivAt F (deriv F t) (t : ℂ) := (hp.diff t).hasDerivAt
      have a2 : HasDerivAt (deriv F) (iteratedDeriv 2 F t) (t : ℂ) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hp.diff.analyticAt (t : ℂ)).deriv.differentiableAt).hasDerivAt
      refine (a2.div a1 (Fl_real J _ t)).congr_deriv ?_
      have := Fl_real (m := m) J (fun _ => 1) t
      field_simp
    have h3 := h2.real_of_complex
    have h4 : (fun x : ℝ => (logDeriv F x).re) = mag m J := funext fun x => (mag_eq J x).symm
    rw [h4] at h3
    rw [h3.deriv] at h1
    have h5 := Fl_moment (m := m) J (fun _ => 1) 2 t
    have h6 := Fl_moment (m := m) J (fun _ => 1) 1 t
    rw [iteratedDeriv_one] at h6
    simp only [rline_one, hS, pow_one] at h5 h6
    rw [← hF] at h5 h6
    rw [h5, h6, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re] at h1
    exact h1.trans (div_le_div_of_nonneg_right hle1 ht.le)
  · intro i
    have h1 := chi_perp_eq (m := m) J ht
    have h2 : chiPerp m J t = gibbs J (unif m Unit t) fun s => co (s ()) (Fin.succ 0) ^ 2 := by
      simp only [chiPerp, univ_unique, sum_singleton, pow_two]
    have h3 : gibbs J (unif m Unit t) (fun s => co (s ()) i.succ ^ 2) =
        gibbs J (unif m Unit t) fun s => co (s ()) (Fin.succ 0) ^ 2 := by
      by_cases hi : i = 0
      · rw [hi]
      have hne : (Fin.succ 0 : Fin (m + 2)) ≠ i.succ := fun h => hi (Fin.succ_injective _ h).symm
      let e : ES m := WithLp.toLp 2 fun j => if j = 0 then t else 0
      have hfix : rotIso hne (Real.pi / 2) e = e := by
        ext k
        rw [rotIso_apply]
        unfold rotFun
        have e1 : e (Fin.succ 0) = 0 := by simp [e]
        have e2 : e i.succ = 0 := by simp [e]
        rw [e1, e2]
        split_ifs with hk hk'
        · rw [hk, e2]; ring
        · rw [hk', e1]; ring
        · rfl
      have h4 := gibbs_iso (V := Unit) J (rotIso hne (Real.pi / 2)) (fun _ => e) (fun _ => e) (fun _ => hfix)
        (A := fun s => co (s ()) i.succ ^ 2) (by fun_prop)
      have h5 : ∀ s : Unit → Sph m, co (sphMap (rotIso hne (Real.pi / 2)) (s ())) i.succ = co (s ()) (Fin.succ 0) := by
        intro s
        rw [co_rot]; simp [rotFun]
      simp only [h5] at h4
      exact h4.symm
    rw [h3, ← h2, h1]
    exact div_le_div_of_nonneg_right hle1 ht.le

/-- The variance of `k · t` in the field `H`. -/
theorem var_le (H k : ES m) (hH : 0 < ‖H‖) :
    ∃ c : ℝ, gib H (fun t => (hdot k t - c) ^ 2) ≤ 2 * (m + 1) * ‖k‖ ^ 2 / ‖H‖ := by
  set t := ‖H‖ with ht
  obtain ⟨U, hU⟩ := exists_iso (t⁻¹ • H) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hH.ne'])
  let e : ES m := WithLp.toLp 2 fun j => if j = 0 then t else 0
  have hUH : U H = e := by
    have h1 : U H = t • U (t⁻¹ • H) := by rw [map_smul, smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
    rw [h1]; ext j; rw [PiLp.smul_apply, hU]; simp [e]
  set k' := U k with hk'
  set J : Unit → Unit → ℝ := fun _ _ => 0 with hJ
  set A := gibbs (V := Unit) J (unif m Unit t) fun s => co (s ()) 0 with hA
  refine ⟨k' 0 * A, ?_⟩
  have hrot : ∀ s : Sph m, hdot k' (sphMap U s) = hdot k s := by
    intro s
    have h1 := U.inner_map_map (s : ES m) k
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
    exact h1
  have h1 : gib H (fun s => (hdot k s - k' 0 * A) ^ 2) =
      gib e fun s => (hdot k' s - k' 0 * A) ^ 2 := by
    rw [gib_eq, gib_eq]
    have h2 := gibbs_iso (V := Unit) J U (fun _ => H) (fun _ => e) (fun _ => hUH)
      (A := fun s => (hdot k' (s ()) - k' 0 * A) ^ 2) (by fun_prop)
    simp only [hrot] at h2
    exact h2
  rw [h1]
  have h3 : ∀ s : Sph m, (hdot k' s - k' 0 * A) ^ 2 ≤
      2 * k' 0 ^ 2 * (co s 0 - A) ^ 2 + 2 * (∑ i : Fin (m + 1), k' i.succ ^ 2) * ∑ i : Fin (m + 1), co s i.succ ^ 2 := by
    intro s
    have h4 : hdot k' s = k' 0 * co s 0 + ∑ i : Fin (m + 1), k' i.succ * co s i.succ := by
      unfold hdot; rw [Fin.sum_univ_succ]
    have h5 := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin (m + 1) => k' i.succ) fun i => co s i.succ
    rw [h4]
    nlinarith [sq_nonneg (k' 0 * (co s 0 - A) - ∑ i : Fin (m + 1), k' i.succ * co s i.succ)]
  refine (gib_mono e (by fun_prop) (by fun_prop) h3).trans ?_
  obtain ⟨v1, v2⟩ := var_axis (m := m) hH
  have hun : ∀ g : Sph m → ℝ, gib e g = gibbs (V := Unit) J (unif m Unit t) fun s => g (s ()) := fun g => gib_eq e g
  have h6 : gib e (fun s => (co s 0 - A) ^ 2) ≤ 1 / t := by
    have e1 : (fun s : Sph m => (co s 0 - A) ^ 2) = fun s => co s 0 ^ 2 + ((-2 * A) * co s 0 + A ^ 2) := by
      funext s; ring
    rw [e1, gib_add e (by fun_prop) (by fun_prop), gib_add e (by fun_prop) (by fun_prop), gib_mul, gib_const,
      hun, hun]
    rw [← hA]
    linarith
  have h7 : gib e (fun s => ∑ i : Fin (m + 1), co s i.succ ^ 2) ≤ (m + 1) * (1 / t) := by
    rw [hun, gibbs_sum univ J (unif m Unit t) (A := fun (i : Fin (m + 1)) s => co (s ()) i.succ ^ 2)
      fun i => by fun_prop]
    refine (sum_le_sum fun i _ => v2 i).trans (le_of_eq ?_)
    simp
  rw [gib_add e (by fun_prop) (by fun_prop), gib_mul, gib_mul]
  have h8 : ‖k‖ ^ 2 = k' 0 ^ 2 + ∑ i : Fin (m + 1), k' i.succ ^ 2 := by
    rw [← U.norm_map k, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have h9 : 0 ≤ ∑ i : Fin (m + 1), k' i.succ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * k' 0 ^ 2 by positivity)
  have h11 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * ∑ i : Fin (m + 1), k' i.succ ^ 2 by positivity)
  have h12 : 2 * k' 0 ^ 2 * (1 / t) ≤ 2 * k' 0 ^ 2 * ((m + 1) * (1 / t)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (m : ℝ) * (1 / t) := by positivity
    linarith
  have h13 : 2 * ((m : ℝ) + 1) * ‖k‖ ^ 2 / t = 2 * k' 0 ^ 2 * ((m + 1) * (1 / t)) +
      2 * (∑ i : Fin (m + 1), k' i.succ ^ 2) * ((m + 1) * (1 / t)) := by rw [h8]; ring
  rw [h13]; linarith

/-- Derivative of an expectation in the field. -/
theorem gib_deriv (H k : ES m) {g : Sph m → ℝ} (hg : Continuous g) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => gib (H + τ • k) g)
      (gib (H + τ • k) (fun t => g t * hdot k t) - gib (H + τ • k) g * gib (H + τ • k) (hdot k)) τ := by
  have hdc : Continuous (hdot (m := m) k) := continuous_hdot k
  have hlin : ∀ (τ : ℝ) t, hdot (H + τ • k) t = hdot H t + τ * hdot k t := by
    intro τ t; unfold hdot
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp; ring
  have key : ∀ {f : Sph m → ℝ}, Continuous f → HasDerivAt
      (fun τ : ℝ => ∫ t, f t * Real.exp (hdot (H + τ • k) t) ∂(sigma m))
      (∫ t, (f t * hdot k t) * Real.exp (hdot (H + τ • k) t) ∂(sigma m)) τ := by
    intro f hf
    have h1 := hasDerivAt_param (sigma m)
      (F := fun z t => (f t : ℂ) * Complex.exp ((hdot H t : ℂ) + z * hdot k t))
      (F' := fun z t => ((f t * hdot k t : ℝ) : ℂ) * Complex.exp ((hdot H t : ℂ) + z * hdot k t))
      (by have : Continuous fun t : Sph m => hdot H t := continuous_hdot H
          fun_prop) (by have : Continuous fun t : Sph m => hdot H t := continuous_hdot H
                        fun_prop) (fun t z => by
        have h2 : HasDerivAt (fun z : ℂ => (hdot H t : ℂ) + z * hdot k t) (hdot k t : ℂ) z := by
          simpa using ((hasDerivAt_id z).mul_const (hdot k t : ℂ)).const_add (hdot H t : ℂ)
        exact (h2.cexp.const_mul (f t : ℂ)).congr_deriv (by push_cast; ring)) (τ : ℂ)
    have h3 := h1.real_of_complex
    have h4 : ∀ (f : Sph m → ℝ) (τ : ℝ), (∫ t, (f t : ℂ) * Complex.exp ((hdot H t : ℂ) + (τ : ℂ) * hdot k t)
        ∂(sigma m)).re = ∫ t, f t * Real.exp (hdot (H + τ • k) t) ∂(sigma m) := by
      intro f τ
      have : ∀ t, (f t : ℂ) * Complex.exp ((hdot H t : ℂ) + (τ : ℂ) * hdot k t) =
          ((f t * Real.exp (hdot (H + τ • k) t) : ℝ) : ℂ) := by
        intro t; rw [hlin]; push_cast; ring
      simp only [this]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    simp only [h4] at h3
    exact h3
  have h1 := key hg
  have h2 := key (f := fun _ => 1) continuous_const
  simp only [one_mul] at h2
  have h3 := (gib_pos (H + τ • k)).ne'
  refine (h1.div h2 h3).congr_deriv ?_
  unfold gib
  field_simp

/-- Dependence of the one-spin law on a strong field. -/
theorem gib_field (H H' : ES m) {ρ : ℝ} (hρ : 0 < ρ) (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ρ ≤ ‖H + τ • (H' - H)‖)
    {g : Sph m → ℝ} (hg : Continuous g) {d : ℝ} (hd : ∀ t t', |g t - g t'| ≤ d) :
    |gib H' g - gib H g| ≤ d * (‖H' - H‖ * Real.sqrt (2 * (m + 1) / ρ)) := by
  set k := H' - H with hk
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd (e1S m) (e1S m))
  have hdc : Continuous (hdot (m := m) k) := continuous_hdot k
  have hb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖gib (H + τ • k) (fun t => g t * hdot k t) -
      gib (H + τ • k) g * gib (H + τ • k) (hdot k)‖ ≤ d * (‖k‖ * Real.sqrt (2 * (m + 1) / ρ)) := by
    intro τ hτ
    set K := H + τ • k with hK
    have hKρ : ρ ≤ ‖K‖ := hseg τ hτ
    obtain ⟨c, hc⟩ := var_le K k (hρ.trans_le hKρ)
    set g₀ := gib K g with hg₀
    have h1 : gib K (fun t => g t * hdot k t) - g₀ * gib K (hdot k) =
        gib K fun t => (g t - g₀) * (hdot k t - c) := by
      have e1 : (fun t : Sph m => (g t - g₀) * (hdot k t - c)) = fun t =>
          g t * hdot k t + ((-g₀) * hdot k t + ((-c) * g t + g₀ * c)) := by funext t; ring
      rw [e1, gib_add K (by fun_prop) (by fun_prop), gib_add K (by fun_prop) (by fun_prop),
        gib_add K (by fun_prop) (by fun_prop), gib_mul, gib_mul, gib_const, ← hg₀]
      ring
    have hosc : ∀ t, |g t - g₀| ≤ d := by
      intro t
      have e1 : g t - g₀ = gib K fun t' => g t + -1 * g t' := by
        rw [gib_add K (by fun_prop) (by fun_prop), gib_mul, gib_const]; ring
      rw [e1]
      refine (gib_abs K (by fun_prop)).trans ?_
      refine (gib_mono K (by fun_prop) (g := fun _ => d) (by fun_prop) fun t' => ?_).trans (gib_const K d).le
      have := hd t t'; rwa [show g t + -1 * g t' = g t - g t' by ring]
    rw [h1, Real.norm_eq_abs]
    refine (gib_abs K (by fun_prop)).trans ?_
    set S := ‖k‖ * Real.sqrt (2 * (m + 1) / ρ) with hS
    have hS2 : S ^ 2 = 2 * (m + 1) * ‖k‖ ^ 2 / ρ := by
      rw [hS, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hvar : gib K (fun t => (hdot k t - c) ^ 2) ≤ S ^ 2 := by
      refine hc.trans ?_
      rw [hS2]; exact div_le_div_of_nonneg_left (by positivity) hρ hKρ
    have h2 : ∀ t, |(g t - g₀) * (hdot k t - c)| ≤ d * |hdot k t - c| := fun t => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hosc t) (abs_nonneg _)
    refine (gib_mono K (by fun_prop) (by fun_prop) h2).trans ?_
    rw [gib_mul]
    refine mul_le_mul_of_nonneg_left ?_ hd0
    -- `E|X| ≤ S` from `E X² ≤ S²`
    have hE0 : 0 ≤ gib K fun t => |hdot k t - c| := by
      have := gib_mono K (f := fun _ => 0) (g := fun t => |hdot k t - c|) (by fun_prop) (by fun_prop)
        fun t => abs_nonneg _
      rwa [gib_const] at this
    set X := gib K fun t => |hdot k t - c| with hX
    have h3 : X ^ 2 ≤ S ^ 2 := by
      have h4 := gib_mono K (f := fun t => 2 * X * |hdot k t - c| + -(X ^ 2)) (g := fun t => (hdot k t - c) ^ 2)
        (by fun_prop) (by fun_prop) fun t => by
          nlinarith [sq_nonneg (|hdot k t - c| - X), sq_abs (hdot k t - c)]
      rw [gib_add K (by fun_prop) (by fun_prop), gib_mul, gib_const, ← hX] at h4
      nlinarith
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun τ : ℝ => gib (H + τ • k) g)
    (f' := fun τ => gib (H + τ • k) (fun t => g t * hdot k t) - gib (H + τ • k) g * gib (H + τ • k) (hdot k))
    (C := d * (‖k‖ * Real.sqrt (2 * (m + 1) / ρ)))
    (fun τ _ => (gib_deriv H k hg τ).hasDerivWithinAt) fun τ hτ => hb τ ⟨hτ.1, hτ.2.le⟩
  have h2 : H + (1 : ℝ) • k = H' := by rw [hk]; simp
  simp only [h2, zero_smul, add_zero] at h1
  exact h1

end LeeYang
