import LeeYang.Cor15a

/-! Corollary 1.5 (b): transverse domination. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem gibbs_add (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) {A B : (V → Sph m) → ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    gibbs J h (fun s => A s + B s) = gibbs J h A + gibbs J h B := by
  have hE := Real.continuous_exp.comp (Er_cont J h)
  unfold gibbs
  rw [← add_div]
  congr 1
  refine Eq.trans ?_ (integral_add (integrable_spins_real (hA.mul hE)) (integrable_spins_real (hB.mul hE)))
  congr 1; funext s; simp only [Pi.mul_apply, Function.comp]; ring

theorem gibbs_mul (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (c : ℝ) (A : (V → Sph m) → ℝ) :
    gibbs J h (fun s => c * A s) = c * gibbs J h A := by
  unfold gibbs
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2; funext s; ring

/-- Rotation of field and observable. -/
theorem gibbs_iso (J : V → V → ℝ)
    (U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))))
    (h h' : V → EuclideanSpace ℝ (Fin (m + 2))) (hU : ∀ x, U (h x) = h' x)
    {A : (V → Sph m) → ℝ} (hA : Continuous A) :
    gibbs J (fun x j => h x j) (fun s => A fun x => sphMap U (s x)) = gibbs J (fun x j => h' x j) A := by
  have hE : ∀ s : V → Sph m, Er J (fun x j => h' x j) (fun x => sphMap U (s x)) =
      Er J (fun x j => h x j) s := by
    intro s
    unfold Er
    simp only [co_dot_iso]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have h1 := U.inner_map_map (s x : EuclideanSpace ℝ (Fin (m + 2))) (h x)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
    rw [hU] at h1
    exact h1
  have key : ∀ {B : (V → Sph m) → ℝ}, Continuous B →
      ∫ s, B (fun x => sphMap U (s x)) ∂(Measure.pi fun _ : V => sigma m) =
        ∫ s, B s ∂(Measure.pi fun _ : V => sigma m) := by
    intro B hB
    have h1 := spins_map (V := V) U (F := fun s => (B s : ℂ)) (Complex.continuous_ofReal.comp hB)
    rw [integral_complex_ofReal, integral_complex_ofReal] at h1
    exact_mod_cast h1
  have hexp := Real.continuous_exp.comp (Er_cont J fun x j => h' x j)
  unfold gibbs
  have k1 := key hexp
  have k2 := key (hA.mul hexp)
  simp only [Pi.mul_apply, Function.comp, hE] at k1 k2
  rw [k1, k2]

/-- Real part of the derivative of a complex expectation at a real field. -/
theorem exC_deriv_zero (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (k : V → Fin (m + 2) → ℂ)
    {A : (V → Sph m) → ℂ} (hA : Continuous A) :
    HasDerivAt (fun z : ℂ => exC J (fun x j => (h x j : ℂ) + z * k x j) A)
      (exC J (fun x j => (h x j : ℂ)) (fun s => A s * ∑ x, dot (k x) (cvec (s x))) -
        exC J (fun x j => (h x j : ℂ)) A *
          exC J (fun x j => (h x j : ℂ)) fun s => ∑ x, dot (k x) (cvec (s x))) 0 := by
  have h1 := hasDerivAt_field J (fun x j => (h x j : ℂ)) k hA 0
  have h2 := hasDerivAt_field J (fun x j => (h x j : ℂ)) k (A := fun _ => 1) continuous_const 0
  simp only [one_mul] at h2
  have h3 : Zrot J (fun x j => (h x j : ℂ) + (0 : ℂ) * k x j) ≠ 0 := by
    simpa using Zrot_real_ne J h
  refine (h1.div h2 h3).congr_deriv ?_
  simp only [zero_mul, add_zero] at h3 ⊢
  unfold exC
  rw [← Zrot_def]
  field_simp

theorem gibbs_exp_ne (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) : gibbs J h (fun _ => 1) = 1 := by
  unfold gibbs; simp only [one_mul]; exact div_self (Zr_pos J h).ne'

/-- `v · s_{x,⊥}`. -/
noncomputable def perp (v : Fin (m + 1) → ℝ) (x : V) (s : V → Sph m) : ℝ :=
  ∑ i : Fin (m + 1), v i * co (s x) i.succ

theorem continuous_perp (v : Fin (m + 1) → ℝ) (x : V) : Continuous (perp (V := V) v x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_co x _)

theorem gform_real (v : Fin (m + 1) → ℝ) (x : V) (s : V → Sph m) :
    gform v (cvec (s x)) = (co (s x) 0 : ℂ) + Complex.I * (perp v x s : ℂ) := by
  unfold gform perp
  simp only [cvec_co]; push_cast; rw [mul_sum]
  congr 1; exact sum_congr rfl fun i _ => by ring

@[fun_prop]
theorem continuous_co0 (j : Fin (m + 2)) : Continuous fun s : Sph m => co s j := by
  unfold co; fun_prop

@[fun_prop]
theorem continuous_perp' (v : Fin (m + 1) → ℝ) (x : V) :
    Continuous fun s : V → Sph m => perp v x s := continuous_perp v x

/-- The reflection of the first coordinate. -/
noncomputable def refl0 (m : ℕ) :
    (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem refl0_apply (w : EuclideanSpace ℝ (Fin (m + 2))) (j : Fin (m + 2)) :
    refl0 m w j = if j = 0 then -w j else w j := by
  show (if j = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (w j) = _
  split_ifs <;> simp

theorem gibbs_refl (J : V → V → ℝ) (h : V → EuclideanSpace ℝ (Fin (m + 2))) (h0 : ∀ x, h x 0 = 0)
    {A : (V → Sph m) → ℝ} (hA : Continuous A) :
    gibbs J (fun x j => h x j) (fun s => A fun x => sphMap (refl0 m) (s x)) =
      gibbs J (fun x j => h x j) A := by
  refine gibbs_iso J (refl0 m) h h (fun x => ?_) hA
  ext j; rw [refl0_apply]; split_ifs with hj
  · subst hj; rw [h0]; simp
  · rfl

theorem co_refl (s : Sph m) (j : Fin (m + 2)) :
    co (sphMap (refl0 m) s) j = if j = 0 then -co s j else co s j := refl0_apply _ j

theorem gibbs_odd (J : V → V → ℝ) (h : V → EuclideanSpace ℝ (Fin (m + 2))) (h0 : ∀ x, h x 0 = 0)
    {A : (V → Sph m) → ℝ} (hA : Continuous A)
    (hodd : ∀ s, A (fun x => sphMap (refl0 m) (s x)) = -A s) : gibbs J (fun x j => h x j) A = 0 := by
  have h1 := gibbs_refl J h h0 hA
  simp only [hodd] at h1
  have h2 := gibbs_mul J (fun x j => h x j) (-1) A
  simp only [neg_one_mul] at h2
  linarith

theorem perp_refl (v : Fin (m + 1) → ℝ) (x : V) (s : V → Sph m) :
    perp v x (fun x => sphMap (refl0 m) (s x)) = perp v x s := by
  unfold perp; simp only [co_refl, Fin.succ_ne_zero, if_false]

/-- The key inequality for `e = e₁`: `T(v,w) ≤ G`. -/
theorem perp_le (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → EuclideanSpace ℝ (Fin (m + 2)))
    (h0 : ∀ x, h x 0 = 0) (x y : V) (v w : Fin (m + 1) → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1)
    (hw : ∑ i, w i ^ 2 ≤ 1) :
    gibbs J (fun x j => h x j) (fun s => perp v x s * perp w y s) -
      gibbs J (fun x j => h x j) (perp v x) * gibbs J (fun x j => h x j) (perp w y) ≤
      gibbs J (fun x j => h x j) fun s => co (s x) 0 * co (s y) 0 := by
  set hr : V → Fin (m + 2) → ℝ := fun x j => h x j with hhr
  set Q := gibbs J hr fun s : V → Sph m => co (s x) 0 * ∑ t, co (s t) 0 with hQ
  -- one-parameter bound with a small longitudinal field at all sites
  have step : ∀ ε : ℝ, 0 < ε → 0 ≤ gibbs J hr (fun s => co (s x) 0 * co (s y) 0) + ε * Q -
      (gibbs J hr (fun s => perp v x s * perp w y s) - gibbs J hr (perp v x) * gibbs J hr (perp w y)) := by
    intro ε hε
    let k : V → Fin (m + 2) → ℂ := fun t j =>
      (if t = y then gvec w j else 0) + ε * (if j = 0 then 1 else 0)
    let A : (V → Sph m) → ℂ := fun s => gform v (cvec (s x))
    have hA : Continuous A := continuous_gform v x
    have hk : ∀ s : V → Sph m, ∑ t, dot (k t) (cvec (s t)) =
        ((co (s y) 0 + ε * ∑ t, co (s t) 0 : ℝ) : ℂ) + Complex.I * (perp w y s : ℂ) := by
      intro s
      have e1 : ∀ t, dot (k t) (cvec (s t)) =
          (if t = y then gform w (cvec (s y)) else 0) + ε * (co (s t) 0 : ℂ) := by
        intro t
        have : dot (k t) (cvec (s t)) = (∑ j, (if t = y then gvec w j else 0) * cvec (s t) j) +
            ε * (co (s t) 0 : ℂ) := by
          unfold dot; simp only [k, add_mul, sum_add_distrib]
          congr 1
          simp [cvec_co]
        rw [this]; congr 1
        split_ifs with ht
        · subst ht; exact dot_gvec w _
        · simp
      simp only [e1, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
      rw [gform_real]; push_cast; ring
    -- positivity along the path
    have hpos : ∀ δ : ℝ, 0 < δ → 0 ≤ (exC J (fun t j => (hr t j : ℂ) + (δ : ℂ) * k t j) A).re := by
      intro δ hδ
      refine re_gform_nonneg J hJ _ (fun t => ?_) x v hv
      rw [mem_Omega_iff]
      have r0 : ((hr t 0 : ℂ) + (δ : ℂ) * k t 0).re = δ * ((if t = y then 1 else 0) + ε) := by
        simp only [k, hhr, h0]; split_ifs <;> simp [gvec]
      have r1 : ∀ i : Fin (m + 1), ((hr t i.succ : ℂ) + (δ : ℂ) * k t i.succ).im =
          δ * (if t = y then w i else 0) := by
        intro i; simp only [k, Fin.succ_ne_zero, if_false]; split_ifs <;> simp [gvec]
      simp only [r0, r1]
      by_cases ht : t = y
      · simp only [if_pos ht, mul_pow, ← mul_sum]
        refine ⟨by positivity, ?_⟩
        have : 1 < (1 + ε) ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_left (hw.trans_lt this) (by positivity)
      · simp only [if_neg ht, mul_zero, zero_add]
        exact ⟨by positivity, by simp; positivity⟩
    have hd := exC_deriv_zero J hr k hA
    -- the value at zero vanishes
    have hc0 : gibbs J hr (fun s : V → Sph m => co (s x) 0) = 0 :=
      gibbs_odd J h h0 (continuous_co x 0) fun s => by rw [co_refl, if_pos rfl]
    have split : ∀ {A1 A2 : (V → Sph m) → ℝ}, Continuous A1 → Continuous A2 →
        exC J (fun x j => (hr x j : ℂ)) (fun s => (A1 s : ℂ) + Complex.I * (A2 s : ℂ)) =
          (gibbs J hr A1 : ℂ) + Complex.I * (gibbs J hr A2 : ℂ) := by
      intro A1 A2 h1 h2
      have := exC_lin J (fun x j => (hr x j : ℂ)) (univ : Finset (Fin 2)) ![1, Complex.I]
        (A := ![fun s => (A1 s : ℂ), fun s => (A2 s : ℂ)]) (by
          intro i; fin_cases i
          · exact Complex.continuous_ofReal.comp h1
          · exact Complex.continuous_ofReal.comp h2)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, exC_real] at this
      exact this
    have cS : Continuous fun s : V → Sph m => ∑ t, co (s t) 0 :=
      continuous_finsetSum _ fun t _ => continuous_co t 0
    have cK : Continuous fun s : V → Sph m => co (s y) 0 + ε * ∑ t, co (s t) 0 :=
      (continuous_co y 0).add (continuous_const.mul cS)
    have hAe : A = fun s => (co (s x) 0 : ℂ) + Complex.I * (perp v x s : ℂ) := funext fun s => gform_real v x s
    have v1 : exC J (fun x j => (hr x j : ℂ)) A = Complex.I * (gibbs J hr (perp v x) : ℂ) := by
      rw [hAe, split (continuous_co x 0) (continuous_perp v x), hc0]; simp
    have v2 : exC J (fun x j => (hr x j : ℂ)) (fun s => ∑ t, dot (k t) (cvec (s t))) =
        (gibbs J hr (fun s => co (s y) 0 + ε * ∑ t, co (s t) 0) : ℂ) +
          Complex.I * (gibbs J hr (perp w y) : ℂ) := by
      simp only [hk]; exact split cK (continuous_perp w y)
    have v3 : exC J (fun x j => (hr x j : ℂ)) (fun s => A s * ∑ t, dot (k t) (cvec (s t))) =
        (gibbs J hr (fun s => co (s x) 0 * (co (s y) 0 + ε * ∑ t, co (s t) 0) +
          -1 * (perp v x s * perp w y s)) : ℂ) +
        Complex.I * (gibbs J hr (fun s => co (s x) 0 * perp w y s +
          perp v x s * (co (s y) 0 + ε * ∑ t, co (s t) 0)) : ℂ) := by
      rw [← split]
      · congr 1; funext s; rw [hk, hAe]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      · exact ((continuous_co x 0).mul cK).add
          (continuous_const.mul ((continuous_perp v x).mul (continuous_perp w y)))
      · exact ((continuous_co x 0).mul (continuous_perp w y)).add ((continuous_perp v x).mul cK)
    rw [v1, v2, v3] at hd
    have hre := (Complex.reCLM.hasFDerivAt (x := exC J (fun x j => (hr x j : ℂ) + (0 : ℂ) * k x j) A)).comp_hasDerivAt
      (0 : ℝ) (by simpa using (hd.comp_ofReal (z := 0)))
    have val0 : (exC J (fun x j => (hr x j : ℂ) + (0 : ℂ) * k x j) A).re = 0 := by
      simp only [zero_mul, add_zero]; rw [v1]; simp
    have hslope := hre.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hslope
    have hge := ge_of_tendsto hslope (b := 0) (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [slope_def_field]
      refine div_nonneg ?_ (by simpa using (Set.mem_Ioi.1 hδ).le)
      show 0 ≤ (exC J (fun x j => (hr x j : ℂ) + ((δ : ℝ) : ℂ) * k x j) A).re -
        (exC J (fun x j => (hr x j : ℂ) + ((0 : ℝ) : ℂ) * k x j) A).re
      rw [Complex.ofReal_zero, val0, sub_zero]; exact hpos δ hδ)
    have e2 : gibbs J hr (fun s => co (s x) 0 * (co (s y) 0 + ε * ∑ t, co (s t) 0) +
          -1 * (perp v x s * perp w y s)) =
        gibbs J hr (fun s => co (s x) 0 * co (s y) 0) + ε * Q -
          gibbs J hr (fun s => perp v x s * perp w y s) := by
      rw [gibbs_add _ _ (A := fun s => co (s x) 0 * (co (s y) 0 + ε * ∑ t, co (s t) 0))
        (B := fun s => -1 * (perp v x s * perp w y s)) (by fun_prop) (by fun_prop), gibbs_mul]
      have : (fun s : V → Sph m => co (s x) 0 * (co (s y) 0 + ε * ∑ t, co (s t) 0)) =
          fun s => co (s x) 0 * co (s y) 0 + ε * (co (s x) 0 * ∑ t, co (s t) 0) := by
        funext s; ring
      rw [this, gibbs_add _ _ (A := fun s => co (s x) 0 * co (s y) 0)
        (B := fun s => ε * (co (s x) 0 * ∑ t, co (s t) 0)) (by fun_prop) (by fun_prop), gibbs_mul]
      ring
    have hge2 : 0 ≤ (((gibbs J hr (fun s => co (s x) 0 * (co (s y) 0 + ε * ∑ t, co (s t) 0) +
          -1 * (perp v x s * perp w y s)) : ℝ) : ℂ) +
        Complex.I * ((gibbs J hr (fun s => co (s x) 0 * perp w y s +
          perp v x s * (co (s y) 0 + ε * ∑ t, co (s t) 0)) : ℝ) : ℂ) -
        Complex.I * ((gibbs J hr (perp v x) : ℝ) : ℂ) *
          (((gibbs J hr (fun s => co (s y) 0 + ε * ∑ t, co (s t) 0) : ℝ) : ℂ) +
            Complex.I * ((gibbs J hr (perp w y) : ℝ) : ℂ))).re := by
      simp only [neg_one_mul]; exact hge
    rw [e2] at hge2
    simp at hge2
    linarith
  -- let `ε → 0`
  by_contra hcon
  push Not at hcon
  set X := gibbs J hr fun s : V → Sph m => co (s x) 0 * co (s y) 0
  set T := gibbs J hr (fun s : V → Sph m => perp v x s * perp w y s) - gibbs J hr (perp v x) * gibbs J hr (perp w y)
  have hgap : 0 < T - X := by linarith
  have h1 := step ((T - X) / (2 * (|Q| + 1))) (by positivity)
  have h2 : (T - X) / (2 * (|Q| + 1)) * Q ≤ (T - X) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [le_abs_self Q, abs_nonneg Q, mul_le_mul_of_nonneg_left (le_abs_self Q) hgap.le]
  linarith

/-- `a · s`. -/
noncomputable def adot (a : EuclideanSpace ℝ (Fin (m + 2))) (s : Sph m) : ℝ := ∑ j, a j * co s j

theorem adot_split (a : EuclideanSpace ℝ (Fin (m + 2))) (x : V) (s : V → Sph m) :
    adot a (s x) = a 0 * co (s x) 0 + perp (fun i => a i.succ) x s := by
  unfold adot perp; rw [Fin.sum_univ_succ]

theorem continuous_adot (a : EuclideanSpace ℝ (Fin (m + 2))) (x : V) :
    Continuous fun s : V → Sph m => adot a (s x) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_co x j)

/-- The truncated correlation `⟨a·s_x ; b·s_y⟩`. -/
noncomputable def trunc (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (a b : EuclideanSpace ℝ (Fin (m + 2)))
    (x y : V) : ℝ :=
  gibbs J h (fun s => adot a (s x) * adot b (s y)) -
    gibbs J h (fun s => adot a (s x)) * gibbs J h fun s => adot b (s y)

theorem trunc_e1 (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → EuclideanSpace ℝ (Fin (m + 2)))
    (h0 : ∀ x, h x 0 = 0) (x y : V) (a b : EuclideanSpace ℝ (Fin (m + 2))) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) :
    trunc J (fun x j => h x j) a b x y ≤ gibbs J (fun x j => h x j) fun s => co (s x) 0 * co (s y) 0 := by
  set hr : V → Fin (m + 2) → ℝ := fun x j => h x j with hhr
  set G := gibbs J hr fun s : V → Sph m => co (s x) 0 * co (s y) 0 with hG
  have hsq : ∀ a : EuclideanSpace ℝ (Fin (m + 2)), ‖a‖ = 1 →
      a 0 ^ 2 + ∑ i : Fin (m + 1), a i.succ ^ 2 = 1 := by
    intro a ha
    have := EuclideanSpace.norm_sq_eq a
    rw [ha, Fin.sum_univ_succ] at this
    simpa using this.symm
  have cx := continuous_co (m := m) x 0
  have cy := continuous_co (m := m) y 0
  have hodd : ∀ (z : V), gibbs J hr (fun s : V → Sph m => co (s z) 0) = 0 := fun z =>
    gibbs_odd J h h0 (continuous_co z 0) fun s => by rw [co_refl, if_pos rfl]
  have hodd2 : ∀ (z t : V) (v : Fin (m + 1) → ℝ), gibbs J hr (fun s => co (s z) 0 * perp v t s) = 0 :=
    fun z t v => gibbs_odd J h h0 ((continuous_co z 0).mul (continuous_perp v t)) fun s => by
      rw [perp_refl, co_refl, if_pos rfl]; ring
  have hG0 : 0 ≤ G := by
    have := perp_le J hJ h h0 x y 0 0 (by simp) (by simp)
    have e : ∀ z, perp (V := V) (m := m) 0 z = fun _ => 0 := fun z => by funext s; simp [perp]
    simp only [e, mul_zero] at this
    have e2 : gibbs J hr (fun _ : V → Sph m => 0) = 0 := by unfold gibbs; simp
    rw [e2] at this; simpa using this
  set va : Fin (m + 1) → ℝ := fun i => a i.succ with hva
  set vb : Fin (m + 1) → ℝ := fun i => b i.succ with hvb
  set T := gibbs J hr (fun s => perp va x s * perp vb y s) -
    gibbs J hr (perp va x) * gibbs J hr (perp vb y) with hT
  have expand : trunc J hr a b x y = a 0 * b 0 * G + T := by
    have m1 : ∀ (a : EuclideanSpace ℝ (Fin (m + 2))) (z : V),
        gibbs J hr (fun s => adot a (s z)) = gibbs J hr (perp (fun i => a i.succ) z) := by
      intro a z
      simp only [adot_split]
      rw [gibbs_add _ _ (A := fun s => a 0 * co (s z) 0) (B := perp (fun i => a i.succ) z)
        (by fun_prop) (continuous_perp _ z), gibbs_mul, hodd]
      ring
    have m2 : gibbs J hr (fun s => adot a (s x) * adot b (s y)) =
        a 0 * b 0 * G + gibbs J hr (fun s => perp va x s * perp vb y s) := by
      have e : (fun s : V → Sph m => adot a (s x) * adot b (s y)) = fun s =>
          (a 0 * b 0 * (co (s x) 0 * co (s y) 0) + perp va x s * perp vb y s) +
          (a 0 * (co (s x) 0 * perp vb y s) + b 0 * (co (s y) 0 * perp va x s)) := by
        funext s; rw [adot_split, adot_split]; ring
      rw [e, gibbs_add _ _ (A := fun s => a 0 * b 0 * (co (s x) 0 * co (s y) 0) + perp va x s * perp vb y s)
          (B := fun s => a 0 * (co (s x) 0 * perp vb y s) + b 0 * (co (s y) 0 * perp va x s))
          (by fun_prop) (by fun_prop),
        gibbs_add _ _ (A := fun s => a 0 * b 0 * (co (s x) 0 * co (s y) 0))
          (B := fun s => perp va x s * perp vb y s) (by fun_prop) (by fun_prop),
        gibbs_add _ _ (A := fun s => a 0 * (co (s x) 0 * perp vb y s))
          (B := fun s => b 0 * (co (s y) 0 * perp va x s)) (by fun_prop) (by fun_prop),
        gibbs_mul, gibbs_mul, gibbs_mul, hodd2, hodd2]
      ring
    unfold trunc; rw [m1, m1, m2]; ring
  -- scaling of the transverse part
  set α := Real.sqrt (∑ i, va i ^ 2) with hα
  set β := Real.sqrt (∑ i, vb i ^ 2) with hβ
  have hα2 : α ^ 2 = ∑ i, va i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hβ2 : β ^ 2 = ∑ i, vb i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have scale : ∀ (v : Fin (m + 1) → ℝ), ∃ u : Fin (m + 1) → ℝ, ∑ i, u i ^ 2 ≤ 1 ∧
      ∀ i, v i = Real.sqrt (∑ i, v i ^ 2) * u i := by
    intro v
    have hv2 : Real.sqrt (∑ i, v i ^ 2) ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    by_cases h : Real.sqrt (∑ i, v i ^ 2) = 0
    · refine ⟨0, by simp, fun i => ?_⟩
      rw [h] at hv2
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 (by simpa using hv2.symm) i (mem_univ i)
      simpa [h] using this
    · refine ⟨fun i => v i / Real.sqrt (∑ i, v i ^ 2), ?_, fun i => by field_simp⟩
      simp only [div_pow, ← sum_div]; rw [hv2, div_self]; rw [← hv2]; positivity
  obtain ⟨ua, hua, hua2⟩ := scale va
  obtain ⟨ub, hub, hub2⟩ := scale vb
  have pa : perp (V := V) va x = fun s => α * perp ua x s := by
    funext s; unfold perp; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hua2 i]; ring
  have pb : perp (V := V) vb y = fun s => β * perp ub y s := by
    funext s; unfold perp; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hub2 i]; ring
  have hTle : T ≤ α * β * G := by
    have h1 := perp_le J hJ h h0 x y ua ub hua hub
    have h2 : T = α * β * (gibbs J hr (fun s => perp ua x s * perp ub y s) -
        gibbs J hr (perp ua x) * gibbs J hr (perp ub y)) := by
      rw [hT, pa, pb, gibbs_mul, gibbs_mul]
      have : (fun s : V → Sph m => α * perp ua x s * (β * perp ub y s)) =
          fun s => α * β * (perp ua x s * perp ub y s) := by funext s; ring
      rw [this, gibbs_mul]; ring
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0 hβ0)
  rw [expand]
  have h3 : a 0 * b 0 + α * β ≤ 1 := by
    have h4 := hsq a ha; have h5 := hsq b hb
    change a 0 ^ 2 + ∑ i, va i ^ 2 = 1 at h4
    change b 0 ^ 2 + ∑ i, vb i ^ 2 = 1 at h5
    rw [← hα2] at h4; rw [← hβ2] at h5
    nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (α - β)]
  nlinarith [mul_le_mul_of_nonneg_right h3 hG0]

/-- **Corollary 1.5(b)**: if all fields are real and orthogonal to the unit vector `e`, then every
truncated two-point function is at most the correlation of the components along `e`. -/
theorem trunc_le (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → EuclideanSpace ℝ (Fin (m + 2)))
    (e : EuclideanSpace ℝ (Fin (m + 2))) (he : ‖e‖ = 1) (h0 : ∀ x, inner ℝ (h x) e = 0) (x y : V)
    (a b : EuclideanSpace ℝ (Fin (m + 2))) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |trunc J (fun x j => h x j) a b x y| ≤
      gibbs J (fun x j => h x j) fun s => adot e (s x) * adot e (s y) := by
  obtain ⟨U, hU⟩ := exists_iso e he
  have hrot : ∀ (a : EuclideanSpace ℝ (Fin (m + 2))) (s : Sph m), adot (U a) (sphMap U s) = adot a s := by
    intro a s
    have h1 := U.inner_map_map (s : EuclideanSpace ℝ (Fin (m + 2))) a
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
    exact h1
  have h0' : ∀ x, U (h x) 0 = 0 := by
    intro x
    have h1 := U.inner_map_map (h x) e
    rw [h0 x] at h1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hU] at h1
    simpa using h1
  have hprod : ∀ a b : EuclideanSpace ℝ (Fin (m + 2)),
      gibbs J (fun x j => h x j) (fun s => adot a (s x) * adot b (s y)) =
        gibbs J (fun x j => U (h x) j) fun s => adot (U a) (s x) * adot (U b) (s y) := by
    intro a b
    have k := gibbs_iso J U h (fun x => U (h x)) (fun _ => rfl)
      (A := fun s => adot (U a) (s x) * adot (U b) (s y))
      ((continuous_adot (U a) x).mul (continuous_adot (U b) y))
    simp only [hrot] at k
    exact k
  have hone : ∀ (a : EuclideanSpace ℝ (Fin (m + 2))) (z : V),
      gibbs J (fun x j => h x j) (fun s => adot a (s z)) =
        gibbs J (fun x j => U (h x) j) fun s => adot (U a) (s z) := by
    intro a z
    have k := gibbs_iso J U h (fun x => U (h x)) (fun _ => rfl)
      (A := fun s => adot (U a) (s z)) (continuous_adot (U a) z)
    simp only [hrot] at k
    exact k
  have ht : ∀ a b, trunc J (fun x j => h x j) a b x y = trunc J (fun x j => U (h x) j) (U a) (U b) x y := by
    intro a b; unfold trunc; rw [hprod, hone, hone]
  have hG : gibbs J (fun x j => h x j) (fun s => adot e (s x) * adot e (s y)) =
      gibbs J (fun x j => U (h x) j) fun s => co (s x) 0 * co (s y) 0 := by
    rw [hprod]
    have : ∀ s : Sph m, adot (U e) s = co s 0 := by intro s; simp [adot, hU]
    simp only [this]
  have hneg : trunc J (fun x j => h x j) (-a) b x y = -trunc J (fun x j => h x j) a b x y := by
    have : ∀ s : Sph m, adot (-a) s = -1 * adot a s := by intro s; simp [adot]
    unfold trunc; simp only [this, mul_assoc]
    rw [gibbs_mul, gibbs_mul]; ring
  rw [hG, abs_le']
  refine ⟨?_, ?_⟩
  · rw [ht]; exact trunc_e1 J hJ (fun x => U (h x)) h0' x y _ _ (by rw [U.norm_map, ha]) (by rw [U.norm_map, hb])
  · rw [← hneg, ht]
    exact trunc_e1 J hJ (fun x => U (h x)) h0' x y _ _ (by rw [U.norm_map, norm_neg, ha]) (by rw [U.norm_map, hb])

end LeeYang
