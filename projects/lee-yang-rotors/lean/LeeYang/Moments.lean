import LeeYang.Cor15b

/-! Moments and Laplace transform of the uniform measure on the sphere. -/

open Finset Filter Topology MeasureTheory MvPolynomial

namespace LeeYang

variable {m : ℕ}

theorem sph_int {f : Sph m → ℝ} (hf : Continuous f) : Integrable f (sigma m) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable K (Eventually.of_forall fun s => hK s trivial)

theorem sph_map (U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))))
    {f : Sph m → ℝ} (hf : Continuous f) : ∫ s, f (sphMap U s) ∂(sigma m) = ∫ s, f s ∂(sigma m) := by
  have h := integral_sphMap U (F := fun s => (f s : ℂ)) (Complex.continuous_ofReal.comp hf)
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

theorem co_sq (s : Sph m) : ∑ j, co s j ^ 2 = 1 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm] at h
  have h1 := EuclideanSpace.real_norm_sq_eq (s : EuclideanSpace ℝ (Fin (m + 2)))
  rw [h] at h1
  show ∑ j, (s : EuclideanSpace ℝ (Fin (m + 2))) j ^ 2 = 1
  rw [← h1]; norm_num

/-- The moments of one coordinate. -/
noncomputable def mom (m n : ℕ) : ℝ := ∫ s, co s 0 ^ n ∂(sigma m)

theorem mean_mom (n : ℕ) : mean m (X (some 0) ^ n) = (mom m n : ℂ) := by
  rw [mean_apply, mom, ← integral_complex_ofReal]
  congr 1; funext s
  rw [map_pow, eval_X]; push_cast; rfl

theorem mom_rec (n : ℕ) : ((m : ℝ) + 2 + n) * mom m (n + 2) = (n + 1) * mom m n := by
  have h1 : ∀ j : Fin (m + 1), mean m (X (some 0) ^ n * X (some j.succ) ^ 2) * ((n : ℂ) + 1) =
      mean m (X (some 0) ^ (n + 2)) := by
    intro j
    have h2 := mean_rot (m := m) 0 j.succ (X (some 0) ^ (n + 1) * X (some j.succ))
    have h3 : rot 0 j.succ (X (some 0) ^ (n + 1) * X (some j.succ) : MvPolynomial (Option (Fin (m + 2))) ℂ) =
        X (some 0) ^ (n + 2) - ((n : ℂ) + 1) • (X (some 0) ^ n * X (some j.succ) ^ 2) := by
      have hne : (some (Fin.succ j) : Option (Fin (m + 2))) ≠ some 0 := by simp
      have hne' : (some 0 : Option (Fin (m + 2))) ≠ some (Fin.succ j) := hne.symm
      unfold rot
      simp only [pderiv_mul, pderiv_pow, pderiv_X_self, pderiv_X_of_ne hne, pderiv_X_of_ne hne',
        MvPolynomial.smul_eq_C_mul, map_add, map_natCast, map_one]
      push_cast [Nat.add_sub_cancel]; ring
    rw [h3, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    rw [h2]; ring
  have h4 : mean m (X (some 0) ^ n) = mean m (X (some 0) ^ (n + 2)) +
      ∑ j : Fin (m + 1), mean m (X (some 0) ^ n * X (some j.succ) ^ 2) := by
    rw [← map_sum, ← map_add]
    simp only [mean_apply]
    congr 1; funext s
    have h5 := onSphere_cone s
    rw [Fin.sum_univ_succ] at h5
    have h6 : onSphere s none = 1 := rfl
    rw [h6] at h5
    simp only [map_add, map_mul, map_pow, map_sum, eval_X, ← mul_sum]
    linear_combination -(onSphere s (some 0)) ^ n * h5
  have h7 : ((n : ℂ) + 1) * mean m (X (some 0) ^ n) =
      ((n : ℂ) + 1) * mean m (X (some 0) ^ (n + 2)) + (m + 1) * mean m (X (some 0) ^ (n + 2)) := by
    rw [h4, mul_add, mul_sum]
    congr 1
    have : ∀ j : Fin (m + 1), ((n : ℂ) + 1) * mean m (X (some 0) ^ n * X (some j.succ) ^ 2) =
        mean m (X (some 0) ^ (n + 2)) := fun j => by rw [mul_comm, h1]
    simp [this]
  rw [mean_mom, mean_mom] at h7
  have h8 : ((n : ℝ) + 1) * mom m n = ((n : ℝ) + 1) * mom m (n + 2) + (m + 1) * mom m (n + 2) := by
    exact_mod_cast h7
  linarith

theorem mom_zero : mom m 0 = 1 := by simp [mom]

theorem co_neg (s : Sph m) (j : Fin (m + 2)) :
    co (sphMap (LinearIsometryEquiv.neg ℝ) s) j = -co s j := by
  show (-(s : EuclideanSpace ℝ (Fin (m + 2)))) j = _
  simp [co]

theorem sph_odd {f : Sph m → ℝ} (hf : Continuous f)
    (h : ∀ s, f (sphMap (LinearIsometryEquiv.neg ℝ) s) = -f s) : ∫ s, f s ∂(sigma m) = 0 := by
  have h1 := sph_map (LinearIsometryEquiv.neg ℝ) hf
  simp only [h, integral_neg] at h1
  linarith

theorem mom_one : mom m 1 = 0 :=
  sph_odd (by fun_prop) fun s => by rw [co_neg]; ring

theorem mom_three : mom m 3 = 0 :=
  sph_odd (by fun_prop) fun s => by rw [co_neg]; ring

theorem mom_two : mom m 2 = 1 / (m + 2) := by
  have := mom_rec (m := m) 0
  rw [mom_zero] at this
  field_simp; push_cast at this; linarith

theorem mom_four : mom m 4 = 3 / ((m + 2) * (m + 4)) := by
  have h1 := mom_rec (m := m) 2
  rw [mom_two] at h1
  push_cast at h1
  field_simp at h1 ⊢; linarith

/-- `E[s_i s_j] = δ_{ij}/D`. -/
theorem mom_pair (i j : Fin (m + 2)) :
    ∫ s : Sph m, co s i * co s j ∂(sigma m) = if i = j then 1 / ((m : ℝ) + 2) else 0 := by
  have key : ∀ i j : Fin (m + 2), i ≠ j → (∫ s : Sph m, co s i * co s j ∂(sigma m) = 0) ∧
      ∫ s : Sph m, co s i ^ 2 ∂(sigma m) = ∫ s : Sph m, co s j ^ 2 ∂(sigma m) := by
    intro i j hij
    have hne : (some i : Option (Fin (m + 2))) ≠ some j := by simpa using hij
    constructor
    · have h1 := mean_rot (m := m) i j (X (some i) ^ 2)
      have h2 : rot i j (X (some i) ^ 2 : MvPolynomial (Option (Fin (m + 2))) ℂ) = (-2 : ℂ) • (X (some i) * X (some j)) := by
        unfold rot
        simp only [pderiv_pow, pderiv_X_self, pderiv_X_of_ne hne, MvPolynomial.smul_eq_C_mul, map_neg,
          map_ofNat]
        push_cast; ring
      rw [h2, map_smul, smul_eq_mul, mul_eq_zero] at h1
      have h3 := h1.resolve_left (by norm_num)
      rw [mean_apply] at h3
      have h4 : ∀ s : Sph m, eval (onSphere s) (X (some i) * X (some j)) = ((co s i * co s j : ℝ) : ℂ) := by
        intro s; rw [map_mul, eval_X, eval_X]; push_cast; rfl
      simp only [h4, integral_complex_ofReal] at h3
      exact_mod_cast h3
    · have h1 := mean_rot (m := m) i j (X (some i) * X (some j))
      have h2 : rot i j (X (some i) * X (some j) : MvPolynomial (Option (Fin (m + 2))) ℂ) = X (some i) ^ 2 - X (some j) ^ 2 := by
        unfold rot
        simp only [pderiv_mul, pderiv_X_self, pderiv_X_of_ne hne, pderiv_X_of_ne hne.symm]; ring
      rw [h2, map_sub, sub_eq_zero, mean_apply, mean_apply] at h1
      have h4 : ∀ (k : Fin (m + 2)) (s : Sph m), eval (onSphere s) (X (some k) ^ 2) = ((co s k ^ 2 : ℝ) : ℂ) := by
        intro k s; rw [map_pow, eval_X]; push_cast; rfl
      simp only [h4, integral_complex_ofReal] at h1
      exact_mod_cast h1
  split_ifs with h
  · subst h
    have h0 : ∫ s : Sph m, co s i ^ 2 ∂(sigma m) = mom m 2 := by
      by_cases hi : i = 0
      · subst hi; rfl
      · exact (key i 0 hi).2
    simp only [← pow_two, h0, mom_two]
  · exact (key i j h).1

/-- Rotation of a real linear functional to the first axis. -/
theorem sph_axis (u : EuclideanSpace ℝ (Fin (m + 2))) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ s : Sph m, f (∑ j, u j * co s j) ∂(sigma m) = ∫ s : Sph m, f (‖u‖ * co s 0) ∂(sigma m) := by
  by_cases hu : ‖u‖ = 0
  · have : u = 0 := norm_eq_zero.1 hu
    subst this; simp
  obtain ⟨U, hU⟩ := exists_iso (‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu])
  have h1 : Continuous fun s : Sph m => f (‖u‖ * co s 0) := by fun_prop
  rw [← sph_map U h1]
  congr 1; funext s; congr 1
  have h2 := U.inner_map_map (s : EuclideanSpace ℝ (Fin (m + 2))) (‖u‖⁻¹ • u)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hU] at h2
  have h3 : co (sphMap U s) 0 = ∑ j, (‖u‖⁻¹ • u) j * co s j := by
    refine Eq.trans ?_ h2; simp; rfl
  rw [h3, mul_sum]
  exact sum_congr rfl fun j _ => by simp; field_simp

/-- `Φ(t) ≤ e^{t²/2D} - κ t⁴`. -/
theorem laplace_le (t : ℝ) : ∫ s : Sph m, Real.exp (t * co s 0) ∂(sigma m) ≤
    Real.exp (t ^ 2 / (2 * (m + 2))) - t ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) := by
  have hD : (0 : ℝ) < m + 2 := by positivity
  have hsymm : ∫ s : Sph m, Real.exp (t * co s 0) ∂(sigma m) =
      ∫ s : Sph m, Real.cosh (t * co s 0) ∂(sigma m) := by
    have h1 : ∫ s : Sph m, Real.sinh (t * co s 0) ∂(sigma m) = 0 :=
      sph_odd (by fun_prop) fun s => by rw [co_neg, mul_neg, Real.sinh_neg]
    have h2 : ∀ s : Sph m, Real.exp (t * co s 0) = Real.cosh (t * co s 0) + Real.sinh (t * co s 0) :=
      fun s => (Real.cosh_add_sinh _).symm
    simp only [h2]
    rw [integral_add (sph_int (by fun_prop)) (sph_int (by fun_prop)), h1, add_zero]
  rw [hsymm]
  have hle : ∀ s : Sph m, |co s 0| ≤ 1 := by
    intro s
    have := sph_coord s 0
    rwa [cvec_co, Complex.norm_real, Real.norm_eq_abs] at this
  -- the series
  have hsum : HasSum (fun k : ℕ => t ^ (2 * k) / (2 * k).factorial * mom m (2 * k))
      (∫ s : Sph m, Real.cosh (t * co s 0) ∂(sigma m)) := by
    have h1 := hasSum_integral_of_summable_integral_norm (μ := sigma m)
      (F := fun (k : ℕ) (s : Sph m) => (t * co s 0) ^ (2 * k) / (2 * k).factorial)
      (fun k => sph_int (by fun_prop)) (by
        refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => norm_nonneg _) (fun k => ?_)
          (Real.hasSum_cosh t).summable
        have h2 : ∀ s : Sph m, ‖(t * co s 0) ^ (2 * k) / ((2 * k).factorial : ℝ)‖ ≤
            t ^ (2 * k) / (2 * k).factorial := by
          intro s
          rw [norm_div, norm_pow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_natCast,
            mul_pow, pow_mul |t|, sq_abs, ← pow_mul]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact mul_le_of_le_one_right (by rw [pow_mul]; positivity) (pow_le_one₀ (abs_nonneg _) (hle s))
        refine (integral_mono (sph_int (by fun_prop)) (integrable_const _) h2).trans ?_
        simp)
    have h3 : ∀ s : Sph m, ∑' k : ℕ, (t * co s 0) ^ (2 * k) / ((2 * k).factorial : ℝ) =
        Real.cosh (t * co s 0) := fun s => (Real.hasSum_cosh _).tsum_eq
    simp only [h3] at h1
    refine h1.congr_fun ?_
    intro k
    unfold mom
    rw [← integral_const_mul]
    congr 1; funext s; ring
  have hexp : HasSum (fun k : ℕ => (t ^ 2 / (2 * (m + 2))) ^ k / k.factorial)
      (Real.exp (t ^ 2 / (2 * (m + 2)))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  -- comparison of coefficients
  have hmn : ∀ k, 0 ≤ mom m (2 * k) := fun k => integral_nonneg fun s => by
    show 0 ≤ co s 0 ^ (2 * k); rw [pow_mul]; positivity
  have hco : ∀ k, mom m (2 * k) / (2 * k).factorial ≤ 1 / ((2 * (m + 2)) ^ k * k.factorial) := by
    intro k
    induction k with
    | zero => simp [mom_zero]
    | succ k ih =>
      have h1 := mom_rec (m := m) (2 * k)
      have h2 : mom m (2 * (k + 1)) = (2 * k + 1) * mom m (2 * k) / (m + 2 + 2 * k) := by
        rw [eq_div_iff (by positivity)]; push_cast at h1; rw [show 2 * (k + 1) = 2 * k + 2 by ring]; linarith
      have h3 : ((2 * (k + 1)).factorial : ℝ) = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have h4 : mom m (2 * (k + 1)) / (2 * (k + 1)).factorial =
          mom m (2 * k) / (2 * k).factorial * (1 / ((m + 2 + 2 * k) * (2 * k + 2))) := by
        rw [h2, h3]; field_simp
      have h5 : 1 / ((2 * ((m : ℝ) + 2)) ^ (k + 1) * (k + 1).factorial) =
          1 / ((2 * (m + 2)) ^ k * k.factorial) * (1 / ((m + 2) * (2 * k + 2))) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      rw [h4, h5]
      refine mul_le_mul ih ?_ (by positivity) (by positivity)
      refine one_div_le_one_div_of_le (by positivity) ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hdiff := hexp.sub hsum
  have h4 : (t ^ 2 / (2 * ((m : ℝ) + 2))) ^ 2 / (2 : ℕ).factorial -
      t ^ (2 * 2) / (2 * 2 : ℕ).factorial * mom m (2 * 2) = t ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) := by
    rw [show 2 * 2 = 4 from rfl, mom_four]
    simp only [Nat.factorial]; push_cast; field_simp; ring
  have h5 := le_hasSum hdiff 2 fun k _ => by
    have h6 : (t ^ 2 / (2 * ((m : ℝ) + 2))) ^ k / k.factorial =
        t ^ (2 * k) * (1 / ((2 * (m + 2)) ^ k * k.factorial)) := by
      rw [div_pow, ← pow_mul]; field_simp
    have h7 : t ^ (2 * k) / (2 * k).factorial * mom m (2 * k) =
        t ^ (2 * k) * (mom m (2 * k) / (2 * k).factorial) := by ring
    rw [h6, h7, ← mul_sub]
    refine mul_nonneg (by rw [pow_mul]; positivity) (sub_nonneg.2 (hco k))
  rw [h4] at h5
  linarith

/-- The Laplace transform of `σ` at complex arguments. -/
noncomputable def phiC (v : Fin (m + 2) → ℂ) : ℂ := ∫ s, Complex.exp (dot v (cvec s)) ∂(sigma m)

theorem continuous_dot0 (v : Fin (m + 2) → ℂ) : Continuous fun s : Sph m => dot v (cvec s) := by
  unfold dot
  simp only [cvec_co]; fun_prop

theorem phiC_le (v : Fin (m + 2) → ℂ) (u : EuclideanSpace ℝ (Fin (m + 2))) (hu : ∀ j, (v j).re = u j) :
    ‖phiC v‖ ≤ Real.exp (‖u‖ ^ 2 / (2 * (m + 2))) - ‖u‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) := by
  refine le_trans ?_ (laplace_le ‖u‖)
  rw [← sph_axis u Real.continuous_exp]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext s
  rw [Complex.norm_exp]
  congr 1
  unfold dot
  rw [Complex.re_sum]
  exact sum_congr rfl fun j _ => by rw [cvec_co, Complex.re_mul_ofReal, hu]

theorem phiC_le_exp (v : Fin (m + 2) → ℂ) (u : EuclideanSpace ℝ (Fin (m + 2))) (hu : ∀ j, (v j).re = u j) :
    ‖phiC v‖ ≤ Real.exp ‖u‖ := by
  have h1 : ‖phiC v‖ ≤ ∫ s : Sph m, Real.exp (‖u‖ * co s 0) ∂(sigma m) := by
    rw [← sph_axis u Real.continuous_exp]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext s
    rw [Complex.norm_exp]
    congr 1
    unfold dot
    rw [Complex.re_sum]
    exact sum_congr rfl fun j _ => by rw [cvec_co, Complex.re_mul_ofReal, hu]
  refine h1.trans ?_
  have h2 : ∀ s : Sph m, Real.exp (‖u‖ * co s 0) ≤ Real.exp ‖u‖ := by
    intro s
    refine Real.exp_le_exp.2 (mul_le_of_le_one_right (norm_nonneg _) ?_)
    have := sph_coord s 0
    rw [cvec_co, Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine (integral_mono (sph_int (by fun_prop)) (integrable_const _) h2).trans ?_
  simp

/-- Pointwise Taylor bound. -/
theorem exp_taylor {A B : ℂ} {a d : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ d) (ha : a ≤ 1) (hd : d ≤ 1) :
    ‖Complex.exp (A + B) - (1 + A + A ^ 2 / 2 + A ^ 3 / 6 + A ^ 4 / 24 + B + B * A)‖ ≤
      9 * a ^ 5 + 9 * d ^ 2 + 9 * (a ^ 2 * d) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hA
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hB
  have he : ∀ x : ℝ, x ≤ 1 → Real.exp x ≤ 3 := fun x hx =>
    (Real.exp_le_exp.2 hx).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hA1 := hA.trans ha
  have hB1 := hB.trans hd
  set P := 1 + A + A ^ 2 / 2 + A ^ 3 / 6 + A ^ 4 / 24 with hP
  have h1 : ‖Complex.exp A - P‖ ≤ a ^ 5 * 3 := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp A 5
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 5)
      (he _ hA1) (Real.exp_pos _).le (by positivity)))
    congr 1; rw [hP]; push_cast; ring
  have h2 : ‖Complex.exp B - 1 - B‖ ≤ d ^ 2 * 3 := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp B 2
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB 2)
      (he _ hB1) (Real.exp_pos _).le (by positivity)))
    congr 1; push_cast; ring
  have h3 : ‖Complex.exp B‖ ≤ 3 := (Complex.norm_exp_le_exp_norm _).trans (he _ hB1)
  have hpow : ∀ k, 2 ≤ k → ‖A‖ ^ k ≤ a ^ 2 := fun k hk =>
    (pow_le_pow_of_le_one (norm_nonneg _) hA1 hk).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)
  have h4 : ‖P - 1 - A‖ ≤ a ^ 2 := by
    have e : P - 1 - A = A ^ 2 / 2 + A ^ 3 / 6 + A ^ 4 / 24 := by rw [hP]; ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    simp only [norm_div, norm_pow, Complex.norm_ofNat]
    have := hpow 2 le_rfl; have := hpow 3 (by norm_num); have := hpow 4 (by norm_num)
    nlinarith [sq_nonneg a]
  have h5 : ‖P‖ ≤ 3 := by
    have : P = (P - 1 - A) + 1 + A := by ring
    rw [this]
    refine (norm_add₃_le).trans ?_
    rw [norm_one]
    have : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha
    linarith
  have e : Complex.exp (A + B) - (P + B + B * A) = (Complex.exp A - P) * Complex.exp B +
      P * (Complex.exp B - 1 - B) + B * (P - 1 - A) := by rw [Complex.exp_add]; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have k1 := mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
  have k2 := mul_le_mul h5 h2 (norm_nonneg _) (by norm_num)
  have k3 := mul_le_mul hB h4 (norm_nonneg _) hd0
  have k4 : 0 ≤ a ^ 2 * d := by positivity
  nlinarith

/-- Taylor expansion of the Laplace transform near zero. -/
theorem phiC_taylor (u : EuclideanSpace ℝ (Fin (m + 2))) (δ : Fin (m + 2) → ℂ) (hu : ‖u‖ ≤ 1)
    (hδ : ∑ j, ‖δ j‖ ≤ 1) :
    ‖phiC (fun j => (u j : ℂ) + δ j) - (1 + ((‖u‖ ^ 2 / (2 * (m + 2)) +
        ‖u‖ ^ 4 / (8 * ((m + 2) * (m + 4))) : ℝ) : ℂ) + (∑ j, δ j * u j) / (m + 2))‖ ≤
      9 * ‖u‖ ^ 5 + 9 * (∑ j, ‖δ j‖) ^ 2 + 9 * (‖u‖ ^ 2 * ∑ j, ‖δ j‖) := by
  set A : Sph m → ℝ := fun s => ∑ j, u j * co s j with hAdef
  set B : Sph m → ℂ := fun s => ∑ j, δ j * co s j with hBdef
  have hAc : Continuous A := by simp only [hAdef]; fun_prop
  have hBc : Continuous B := by simp only [hBdef]; fun_prop
  have hA : ∀ s, ‖(A s : ℂ)‖ ≤ ‖u‖ := by
    intro s
    rw [Complex.norm_real]
    have h1 := abs_real_inner_le_norm (s : EuclideanSpace ℝ (Fin (m + 2))) u
    have h2 : ‖(s : EuclideanSpace ℝ (Fin (m + 2)))‖ = 1 := by simpa using s.2
    rw [h2, one_mul] at h1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
    exact h1
  have hB : ∀ s, ‖B s‖ ≤ ∑ j, ‖δ j‖ := by
    intro s
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (sph_coord s j)
  have hdot : ∀ s, dot (fun j => (u j : ℂ) + δ j) (cvec s) = (A s : ℂ) + B s := by
    intro s; simp only [dot, hAdef, hBdef, cvec_co, add_mul, sum_add_distrib]; push_cast; rfl
  -- the integral of the Taylor polynomial
  have pw : ∀ k, ∫ s, A s ^ k ∂(sigma m) = ‖u‖ ^ k * mom m k := by
    intro k
    rw [hAdef, sph_axis u (f := fun x => x ^ k) (by fun_prop), mom, ← integral_const_mul]
    congr 1; funext s; rw [mul_pow]
  have pwc : ∀ k, ∫ s, (A s : ℂ) ^ k ∂(sigma m) = ((‖u‖ ^ k * mom m k : ℝ) : ℂ) := by
    intro k; rw [← pw, ← integral_complex_ofReal]; congr 1; funext s; push_cast; rfl
  have pB : ∫ s, B s ∂(sigma m) = 0 := by
    have h1 := integral_sphMap (LinearIsometryEquiv.neg ℝ) hBc
    have h2 : ∀ s, B (sphMap (LinearIsometryEquiv.neg ℝ) s) = -B s := by
      intro s; simp only [hBdef, co_neg]; push_cast; simp
    simp only [h2, integral_neg] at h1
    linear_combination -h1 / 2
  have pBA : ∫ s, B s * A s ∂(sigma m) = (∑ j, δ j * u j) / (m + 2) := by
    have e : ∀ s, B s * A s = ∑ i, ∑ j, δ i * u j * ((co s i * co s j : ℝ) : ℂ) := by
      intro s; simp only [hAdef, hBdef]; push_cast; rw [sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_sph (by fun_prop)]
    have e2 : ∀ i, ∫ s, ∑ j, δ i * u j * ((co s i * co s j : ℝ) : ℂ) ∂(sigma m) =
        δ i * u i / (m + 2) := by
      intro i
      rw [integral_finsetSum _ fun j _ => integrable_sph (by fun_prop)]
      simp only [integral_const_mul, integral_complex_ofReal, mom_pair]
      rw [sum_eq_single i]
      · simp; ring
      · intro j _ hj; rw [if_neg (Ne.symm hj)]; simp
      · simp
    simp only [e2, sum_div]
  have hmain : ∫ s, (1 + (A s : ℂ) + (A s : ℂ) ^ 2 / 2 + (A s : ℂ) ^ 3 / 6 + (A s : ℂ) ^ 4 / 24 + B s +
      B s * A s) ∂(sigma m) = 1 + ((‖u‖ ^ 2 / (2 * (m + 2)) +
        ‖u‖ ^ 4 / (8 * ((m + 2) * (m + 4))) : ℝ) : ℂ) + (∑ j, δ j * u j) / (m + 2) := by
    have c1 : Continuous fun s => (A s : ℂ) := Complex.continuous_ofReal.comp hAc
    rw [integral_add (integrable_sph (by fun_prop)) (integrable_sph (by fun_prop)),
      integral_add (integrable_sph (by fun_prop)) (integrable_sph (by fun_prop)),
      integral_add (integrable_sph (by fun_prop)) (integrable_sph (by fun_prop)),
      integral_add (integrable_sph (by fun_prop)) (integrable_sph (by fun_prop)),
      integral_add (integrable_sph (by fun_prop)) (integrable_sph (by fun_prop)),
      integral_add (integrable_sph (by fun_prop)) (integrable_sph (by fun_prop)), pB, pBA]
    simp only [integral_div, pwc]
    have p1 := pwc 1
    simp only [pow_one] at p1
    rw [p1, mom_one, mom_two, mom_three, mom_four]
    have : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne'
    have : ((m : ℂ) + 4) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (m : ℝ) + 4).ne'
    simp; field_simp; ring
  rw [← hmain, phiC, ← integral_sub]
  · refine (norm_integral_le_of_norm_le_const (C := 9 * ‖u‖ ^ 5 + 9 * (∑ j, ‖δ j‖) ^ 2 +
      9 * (‖u‖ ^ 2 * ∑ j, ‖δ j‖)) (Eventually.of_forall fun s => ?_)).trans (by simp)
    rw [hdot]
    exact exp_taylor (hA s) (hB s) hu hδ
  · exact integrable_sph (Complex.continuous_exp.comp (continuous_dot0 _))
  · have c1 : Continuous fun s => (A s : ℂ) := Complex.continuous_ofReal.comp hAc
    exact integrable_sph (by fun_prop)

end LeeYang
