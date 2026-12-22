import LeeYang.Super
import LeeYang.HolLog
import LeeYang.Phi4

/-! Corollary 1.4 (c): the pressure is holomorphic in the field. -/

open Finset Filter Topology MeasureTheory Function

namespace LeeYang

variable {m ν : ℕ}

local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

/-- The partition function of a finite set `A ⊂ ℤ^ν` with couplings `J(x - y)` in the uniform field `h`. -/
noncomputable def ZA (m : ℕ) (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) (h : Fin (m + 2) → ℂ) : ℂ :=
  Zrot (JA J A) fun _ => h

/-- The partition function in the field `z e₁`. -/
noncomputable def fA (m : ℕ) (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) (z : ℂ) : ℂ :=
  Zrot (JA J A) (unifC m A z)

theorem Zrot_line_diff {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (h k : V → Fin (m + 2) → ℂ) :
    Differentiable ℂ fun z : ℂ => Zrot J fun x j => h x j + z * k x j := by
  intro z
  have h2 := hasDerivAt_field J h k (A := fun _ => 1) continuous_const z
  simp only [one_mul] at h2
  exact h2.differentiableAt

theorem fA_diff (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) : Differentiable ℂ (fA m J A) := by
  have h1 := Zrot_line_diff (JA J A) (fun _ _ => (0 : ℂ)) (unifC m A 1)
  have e : ∀ z : ℂ, (fun (x : A) (j : Fin (m + 2)) => (0 : ℂ) + z * unifC m A 1 x j) = unifC m A z := by
    intro z; funext x j; unfold unifC; split_ifs <;> simp
  simp only [e] at h1
  exact h1

theorem unifC_real {V : Type*} (H : ℝ) : unifC m V (H : ℂ) = fun x j => ((unif m V H x j : ℝ) : ℂ) := by
  funext v l; unfold unifC unif; split_ifs <;> simp

theorem fA_real (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) (x : ℝ) :
    fA m J A x = (Zr (JA J A) (unif m A x) : ℂ) := by
  unfold fA; rw [unifC_real, Zrot_real]; rfl

theorem pair_le (s t : Sph m) : ∑ j, co s j * co t j ≤ 1 := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun j => co s j) fun j => co t j
  rw [co_sq, co_sq, one_mul] at h1
  exact (abs_le_of_sq_le_sq' (by simpa using h1) zero_le_one).2

theorem Er_le {J : (Fin ν → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) (hsum : Summable J) (A : Finset (Fin ν → ℤ)) (H : ℝ)
    (s : A → Sph m) : Er (JA J A) (unif m A H) s ≤ A.card * (|H| + 1 / 2 * ∑' x, J x) := by
  unfold Er
  have h1 : ∀ x : A, ∑ y, (if x = y then 0 else JA J A x y * ∑ j, co (s x) j * co (s y) j) ≤ ∑' x, J x := by
    intro x
    have h2 : ∀ y : A, (if x = y then 0 else JA J A x y * ∑ j, co (s x) j * co (s y) j) ≤ J (x.1 - y.1) := by
      intro y; split_ifs
      · exact hJ _
      · exact mul_le_of_le_one_right (hJ _) (pair_le _ _)
    refine (sum_le_sum fun y _ => h2 y).trans ?_
    have h3 : ∑ y : A, J (x.1 - y.1) = ∑ z ∈ univ.map ⟨fun y : A => x.1 - y.1, fun y y' h => Subtype.ext (sub_right_injective h)⟩, J z := by
      rw [sum_map]; rfl
    rw [h3]
    exact hsum.sum_le_tsum _ fun z _ => hJ z
  have h2 : ∀ x : A, ∑ j, unif m A H x j * co (s x) j ≤ |H| := by
    intro x
    have : ∑ j, unif m A H x j * co (s x) j = H * co (s x) 0 := by simp [unif]
    rw [this]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (co_abs _ _)
  have h3 := sum_le_sum fun x (_ : x ∈ (univ : Finset A)) => h1 x
  have h4 := sum_le_sum fun x (_ : x ∈ (univ : Finset A)) => h2 x
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at h3 h4
  linarith

theorem fA_bound {J : (Fin ν → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) (hsum : Summable J) (A : Finset (Fin ν → ℤ)) (z : ℂ) :
    ‖fA m J A z‖ ≤ Real.exp (A.card * (‖z‖ + 1 / 2 * ∑' x, J x)) := by
  unfold fA
  rw [Zrot_def]
  have h1 : ∀ s : A → Sph m, ‖Complex.exp (Ec (JA J A) (unifC m A z) s)‖ ≤
      Real.exp (A.card * (‖z‖ + 1 / 2 * ∑' x, J x)) := by
    intro s
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h2 : (Ec (JA J A) (unifC m A z) s).re = Er (JA J A) (unif m A z.re) s := by
      have h3 := Ec_real (JA J A) (unif m A z.re) s
      have h4 : Ec (JA J A) (unifC m A z) s = Ec (JA J A) (fun x j => ((unif m A z.re x j : ℝ) : ℂ)) s +
          ((∑ x, z.im * co (s x) 0 : ℝ) : ℂ) * Complex.I := by
        unfold Ec
        rw [add_assoc]; congr 1
        push_cast
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [dot, unifC, unif, cvec_co, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, apply_ite (Complex.ofReal),
          Complex.ofReal_zero]
        conv_lhs => rw [← Complex.re_add_im z]
        ring
      rw [h4, h3]; simp [-Complex.ofReal_sum]
    rw [h2]
    refine (Er_le hJ hsum A z.re s).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith [Complex.abs_re_le_norm z]
  have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : A => sigma m) (Eventually.of_forall h1)
  simpa using h2

theorem Zr_lip (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) (H H' : ℝ) :
    Real.log (Zr (JA J A) (unif m A H')) - Real.log (Zr (JA J A) (unif m A H)) ≤ A.card * |H' - H| := by
  have hE : ∀ s : A → Sph m, Er (JA J A) (unif m A H') s ≤ A.card * |H' - H| + Er (JA J A) (unif m A H) s := by
    intro s
    have e1 : ∀ H : ℝ, ∑ x : A, ∑ j, unif m A H x j * co (s x) j = H * ∑ x : A, co (s x) 0 := by
      intro H; rw [mul_sum]; exact sum_congr rfl fun x _ => by simp [unif]
    have e2 : |∑ x : A, co (s x) 0| ≤ A.card := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => co_abs (s x) 0).trans ?_)
      simp
    have e3 : (H' - H) * ∑ x : A, co (s x) 0 ≤ |H' - H| * A.card := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    unfold Er; rw [e1, e1]; linarith
  have h1 : Zr (JA J A) (unif m A H') ≤ Real.exp (A.card * |H' - H|) * Zr (JA J A) (unif m A H) := by
    unfold Zr
    rw [← integral_const_mul]
    refine integral_mono (integrable_spins_real (Real.continuous_exp.comp (Er_cont _ _)))
      ((integrable_spins_real (Real.continuous_exp.comp (Er_cont _ _))).const_mul _) fun s => ?_
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hE s)
  have h2 := Real.log_le_log (Zr_pos' _ _) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (Zr_pos' _ _).ne', Real.log_exp] at h2
  linarith

/-! ### Reduction to one variable -/

/-- The square root of `h·h` with positive real part. -/
noncomputable def wr (h : Fin (m + 2) → ℂ) : ℂ := Complex.exp (Complex.log (∑ j, h j ^ 2) / 2)

theorem wr_mem {h : Fin (m + 2) → ℂ} (hh : h ∈ Omega m) : wr h ∈ RHP := by
  have h1 := Complex.mem_slitPlane_iff_arg.1 (Omega_sq hh)
  show 0 < (Complex.exp _).re
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h2 : (Complex.log (∑ j, h j ^ 2) / 2).im = Complex.arg (∑ j, h j ^ 2) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [h2]
  have h3 := Complex.neg_pi_lt_arg (∑ j, h j ^ 2)
  have h4 := lt_of_le_of_ne (Complex.arg_le_pi (∑ j, h j ^ 2)) h1.1
  constructor <;> linarith

theorem wr_diff : DifferentiableOn ℂ (wr (m := m)) (Omega m) := by
  intro h hh
  have h1 : DifferentiableAt ℂ (fun h : Fin (m + 2) → ℂ => ∑ j, h j ^ 2) h := by fun_prop
  have h2 := h1.clog (Omega_sq hh)
  have h3 : DifferentiableAt ℂ (fun h : Fin (m + 2) → ℂ => Complex.log (∑ j, h j ^ 2) / 2) h := by
    simp only [div_eq_mul_inv]; exact h2.mul_const _
  exact h3.cexp.differentiableWithinAt

theorem wr_real (e : ES m) (he : e ≠ 0) : wr (fun j => ((e j : ℝ) : ℂ)) = (‖e‖ : ℂ) := by
  have h0 : 0 < ‖e‖ := norm_pos_iff.2 he
  have h1 : ∑ j, ((e j : ℝ) : ℂ) ^ 2 = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
  unfold wr
  rw [h1, ← Complex.ofReal_log (by positivity), Real.log_pow, show ((((2 : ℕ) : ℝ) * Real.log ‖e‖ : ℝ) : ℂ) / 2 =
    ((Real.log ‖e‖ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Real.exp_log h0]

theorem ZA_real_field (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) (e : ES m) (he : e ≠ 0) :
    ZA m J A (fun j => ((e j : ℝ) : ℂ)) = fA m J A (‖e‖ : ℂ) := by
  have h0 : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  obtain ⟨U, hU⟩ := exists_iso (‖e‖⁻¹ • e) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  have h1 := Zrot_rot (JA J A) U (fun _ => (‖e‖ : ℂ)) (‖e‖⁻¹ • e)
  have e1 : (fun (_ : A) (j : Fin (m + 2)) => (‖e‖ : ℂ) * ((U (‖e‖⁻¹ • e) j : ℝ) : ℂ)) = unifC m A (‖e‖ : ℂ) := by
    funext x j; rw [hU]; unfold unifC; split_ifs <;> simp
  have e2 : (fun (_ : A) (j : Fin (m + 2)) => (‖e‖ : ℂ) * (((‖e‖⁻¹ • e) j : ℝ) : ℂ)) = fun _ j => ((e j : ℝ) : ℂ) := by
    funext x j
    rw [PiLp.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, mul_inv_cancel_left₀ h0]
  rw [e1, e2] at h1
  exact h1.symm

/-- By rotation invariance and the identity theorem, `Z_A(h)` depends only on `h·h`. -/
theorem ZA_eq (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) {h : Fin (m + 2) → ℂ} (hh : h ∈ Omega m) :
    ZA m J A h = fA m J A (wr h) := by
  let u : Fin (m + 2) → ℝ := fun j => (h j).re
  let v : Fin (m + 2) → ℝ := fun j => (h j).im
  let γ : ℂ → Fin (m + 2) → ℂ := fun z j => (u j : ℂ) + z * v j
  have hγ : Differentiable ℂ γ := by
    rw [differentiable_pi]; intro j; simp only [γ]; fun_prop
  let S : Set ℂ := γ ⁻¹' Omega m
  have hSo : IsOpen S := isOpen_Omega.preimage hγ.continuous
  have hSc : Convex ℝ S := by
    intro z hz z' hz' a b ha hb hab
    have h1 := convex_Omega (m := m) hz hz' ha hb hab
    have h2 : γ (a • z + b • z') = a • γ z + b • γ z' := by
      funext j
      simp only [γ, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      have : (a : ℂ) + b = 1 := by exact_mod_cast hab
      linear_combination -(u j : ℂ) * this
    show γ (a • z + b • z') ∈ Omega m
    rw [h2]; exact h1
  have hh' := (mem_Omega_iff h).1 hh
  have h0 : (0 : ℂ) ∈ S := by
    show γ 0 ∈ Omega m
    rw [mem_Omega_iff]
    simp only [γ, u, zero_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hh'.1, by simp; exact pow_pos hh'.1 2⟩
  have hI : γ Complex.I = h := by
    funext j; simp only [γ, u, v]; rw [mul_comm]; exact Complex.re_add_im _
  have hIS : Complex.I ∈ S := by show γ Complex.I ∈ Omega m; rw [hI]; exact hh
  have hF : DifferentiableOn ℂ (fun z => ZA m J A (γ z)) S :=
    (Zrot_line_diff (JA J A) (fun _ j => (u j : ℂ)) fun _ j => (v j : ℂ)).differentiableOn
  have hG : DifferentiableOn ℂ (fun z => fA m J A (wr (γ z))) S := by
    intro z hz
    have h1 := ((wr_diff (m := m)).differentiableAt (isOpen_Omega.mem_nhds (show γ z ∈ Omega m from hz))).comp z (hγ z)
    exact ((fA_diff J A _).comp z h1).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ZA m J A (γ z) = fA m J A (wr (γ z)) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.2 hx
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ S := nhdsWithin_le_nhds (hSo.mem_nhds h0)
    filter_upwards [h1.eventually h2] with x hx
    let e : ES m := WithLp.toLp 2 fun j => u j + x * v j
    have he : γ x = fun j => ((e j : ℝ) : ℂ) := by funext j; simp [γ, e]
    have hx' : γ x ∈ Omega m := hx
    have hne : e ≠ 0 := by
      intro h3
      have h4 := ((mem_Omega_iff _).1 hx').1
      rw [he, h3] at h4; simp at h4
    rw [he, ZA_real_field J A e hne, wr_real e hne]
  have h1 := (hF.analyticOnNhd hSo).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hSo)
    hSc.isPreconnected h0 hfreq hIS
  simp only [hI] at h1
  exact h1

/-- The logarithm of `Z_A` on `Ω` that is real for real fields. -/
noncomputable def LA (m : ℕ) (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) (h : Fin (m + 2) → ℂ) : ℂ :=
  hlog (fA m J A) (wr h)

/-- **Corollary 1.4(c)**: the infinite-volume pressure of a translation-invariant model exists and is
holomorphic on `Ω`. For real fields it is a real-analytic function of `|h| > 0`. -/
theorem pressure (m ν : ℕ) (J : (Fin ν → ℤ) → ℝ) (hJ : ∀ x, 0 ≤ J x) (hJs : ∀ x, J (-x) = J x) (hsum : Summable J) :
    (∀ A, DifferentiableOn ℂ (LA m J A) (Omega m) ∧ (∀ h ∈ Omega m, Complex.exp (LA m J A h) = ZA m J A h) ∧
      ∀ e : EuclideanSpace ℝ (Fin (m + 2)), 0 < e 0 →
        LA m J A (fun j => ((e j : ℝ) : ℂ)) = (Real.log (Zr (JA J A) fun _ j => e j) : ℂ)) ∧
    ∃ p : (Fin (m + 2) → ℂ) → ℂ, DifferentiableOn ℂ p (Omega m) ∧
      (∀ {ι : Type} (l : Filter ι) (a : ι → Fin ν → ℤ) (N : ι → Fin ν → ℕ), (∀ i, Tendsto (fun n => N n i) l atTop) →
        TendstoLocallyUniformlyOn (fun n h => LA m J (lbox (a n) (N n)) h / ((lbox (a n) (N n)).card : ℂ)) p l
          (Omega m)) ∧
      ∃ q : ℝ → ℝ, AnalyticOnNhd ℝ q (Set.Ioi 0) ∧
        ∀ {ι : Type} (l : Filter ι) (a : ι → Fin ν → ℤ) (N : ι → Fin ν → ℕ), (∀ i, Tendsto (fun n => N n i) l atTop) →
          ∀ e : EuclideanSpace ℝ (Fin (m + 2)), e ≠ 0 →
            Tendsto (fun n => Real.log (Zr (JA J (lbox (a n) (N n))) fun _ j => e j) / (lbox (a n) (N n)).card) l
              (𝓝 (q ‖e‖)) := by
  have hne : ∀ A, ∀ z ∈ RHP, fA m J A z ≠ 0 := fun A z hz =>
    main_ne_zero (JA J A) (fun _ _ => hJ _) _ (unifC_Omega hz)
  have hspec := fun A => hlog_spec (fA_diff (m := m) J A) (hne A) fun x _ =>
    ⟨_, Zr_pos' (JA J A) (unif m A x), fA_real J A x⟩
  have hlogr : ∀ A (x : ℝ), 0 < x → hlog (fA m J A) x = (P m J x A : ℂ) := by
    intro A x hx
    rw [(hspec A).2.2 x hx, fA_real, Complex.norm_real, Real.norm_of_nonneg (Zr_pos' _ _).le]; rfl
  have hZre : ∀ A (e : ES m), e ≠ 0 → Zr (JA J A) (fun _ j => e j) = Zr (JA J A) (unif m A ‖e‖) := by
    intro A e he
    have h1 := ZA_real_field J A e he
    rw [fA_real] at h1
    have h2 := Zrot_real (JA J A) fun _ j => e j
    exact Complex.ofReal_injective (h2.symm.trans h1)
  have hene : ∀ e : ES m, 0 < e 0 → e ≠ 0 := fun e he h => by rw [h] at he; simp at he
  set Jb := 1 / 2 * ∑' x, J x with hJb
  have hJb0 : 0 ≤ Jb := mul_nonneg (by norm_num) (tsum_nonneg hJ)
  let ι₀ := (Fin ν → ℤ) × (Fin ν → ℕ)
  let l₀ : Filter ι₀ := ⊤ ×ˢ Filter.pi fun _ : Fin ν => atTop
  let bx : ι₀ → Finset (Fin ν → ℤ) := fun n => lbox n.1 n.2
  obtain ⟨Q, hQd, hQ⟩ := vitali_RHP (l := l₀) (u := fun n z => hlog (fA m J (bx n)) z / ((bx n).card : ℂ))
    (r := fun n x => P m J x (bx n) / (bx n).card) (fun n => (hspec _).1.div_const _) hJb0
    (fun n z hz => by
      have h1 : (hlog (fA m J (bx n)) z).re ≤ (bx n).card * (‖z‖ + Jb) := by
        have h2 := fA_bound (m := m) hJ hsum (bx n) z
        rw [← (hspec (bx n)).2.1 z hz, Complex.norm_exp] at h2
        exact Real.exp_le_exp.1 h2
      have h3 : (hlog (fA m J (bx n)) z / ((bx n).card : ℂ)).re = (hlog (fA m J (bx n)) z).re / (bx n).card :=
        Complex.div_natCast_re _ _
      rw [h3]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) (by rw [mul_comm]; exact h1))
    (fun n x hx => by
      show hlog _ _ / _ = _
      rw [hlogr _ x hx]; push_cast; rfl)
    (fun n x hx => div_nonneg (P_nonneg hJ hJs hx _) (Nat.cast_nonneg _))
    (fun n x y _ _ => by
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (bx n).card)]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (abs_nonneg _) ?_
      rw [mul_comm, abs_le]
      have h1 := Zr_lip (m := m) J (bx n) y x
      have h2 := Zr_lip (m := m) J (bx n) x y
      rw [abs_sub_comm y x] at h2
      unfold P
      constructor <;> linarith)
    (fun x hx => by
      obtain ⟨c, hc⟩ := P_limit (m := m) hJ hJs hx (B := |x| + Jb) fun A => by
        unfold P
        rw [← Real.log_exp (A.card * (|x| + Jb))]
        refine Real.log_le_log (Zr_pos' _ _) ?_
        have h1 := fA_bound (m := m) hJ hsum A x
        rwa [fA_real, Complex.norm_real, Real.norm_of_nonneg (Zr_pos' _ _).le, Complex.norm_real, Real.norm_eq_abs] at h1
      refine ⟨c, (hc.comp tendsto_snd).congr fun n => ?_⟩
      show P m J x (lbox 0 n.2) / (lbox 0 n.2).card = P m J x (lbox n.1 n.2) / (lbox n.1 n.2).card
      rw [card_lbox, card_lbox]; unfold P; rw [Zr_lbox J x n.1])
  have hseq : ∀ {ι : Type} (l : Filter ι) (a : ι → Fin ν → ℤ) (N : ι → Fin ν → ℕ),
      (∀ i, Tendsto (fun n => N n i) l atTop) → Tendsto (fun n => ((a n, N n) : ι₀)) l l₀ := fun l a N hN =>
    tendsto_top.prodMk (tendsto_pi.2 hN)
  refine ⟨fun A => ⟨(hspec A).1.comp wr_diff fun h hh => wr_mem hh, fun h hh => ?_, fun e he => ?_⟩,
    fun h => Q (wr h), hQd.comp wr_diff fun h hh => wr_mem hh, fun l a N hN => ?_, fun x => (Q x).re,
    fun x hx => ?_, fun l a N hN e he => ?_⟩
  · rw [ZA_eq J A hh]; exact (hspec A).2.1 _ (wr_mem hh)
  · unfold LA
    rw [wr_real e (hene e he), hlogr A _ (norm_pos_iff.2 (hene e he)), hZre A e (hene e he)]; rfl
  · have h1 := hQ.comp wr (fun h hh => wr_mem hh) (wr_diff (m := m)).continuousOn
    intro W hW h hh
    obtain ⟨t, ht, h2⟩ := h1 W hW h hh
    exact ⟨t, ht, (hseq l a N hN).eventually h2⟩
  · have hx' : (x : ℂ) ∈ RHP := by show 0 < (x : ℂ).re; simpa using hx
    exact (hQd.analyticAt (isOpen_RHP.mem_nhds hx')).re_ofReal
  · have h0 : 0 < ‖e‖ := norm_pos_iff.2 he
    have hx' : (‖e‖ : ℂ) ∈ RHP := by show 0 < (‖e‖ : ℂ).re; simpa using h0
    have h1 := (hQ.tendsto_at hx').comp (hseq l a N hN)
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    refine h2.congr fun n => ?_
    show (hlog (fA m J (lbox (a n) (N n))) (‖e‖ : ℂ) / ((lbox (a n) (N n)).card : ℂ)).re = _
    rw [Complex.div_natCast_re, hlogr _ _ h0, Complex.ofReal_re, hZre _ e he]; rfl

end LeeYang
