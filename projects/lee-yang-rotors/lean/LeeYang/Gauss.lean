import LeeYang.Moments

/-! Gaussian linearization: integrating out Gaussian vectors that are coupled to rotors gives a
ferromagnetic rotor model. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ}

local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

theorem gauss_int {b : ℝ} (hb : 0 < b) : Integrable fun x : ES m => Real.exp (-b * ‖x‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ES m) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  show ‖Complex.exp _‖ = _
  rw [Complex.norm_exp]; congr 1; simp [← Complex.ofReal_pow]

theorem prod_phiC {P : Type*} [Fintype P] (v : P → Fin (m + 2) → ℂ) :
    ∏ q, phiC (v q) = ∫ s : P → Sph m, Complex.exp (∑ q, dot (v q) (cvec (s q)))
      ∂(Measure.pi fun _ => sigma m) := by
  simp only [Complex.exp_sum, phiC]
  exact (integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun q (s : Sph m) => Complex.exp (dot (v q) (cvec s)))).symm

variable {K P : Type u} [Fintype K] [Fintype P] [DecidableEq P]

theorem gauss_block (p : K → ℝ) (hp : ∀ κ, 0 < p κ) (M : K → P → ℝ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ h : P → Fin (m + 2) → ℂ,
      ∫ χ : K → ES m, Complex.exp ((-∑ κ, p κ / 2 * ‖χ κ‖ ^ 2 : ℝ) : ℂ) *
        ∏ q, phiC (fun j => ((∑ κ, M κ q * χ κ j : ℝ) : ℂ) + h q j) =
      C * Zrot (fun q q' => ∑ κ, M κ q * M κ q' / p κ) h := by
  set J' : P → P → ℝ := fun q q' => ∑ κ, M κ q * M κ q' / p κ with hJ'
  set C₁ : ℂ := ∏ κ, ((Real.pi : ℂ) / ((p κ / 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ (ES m) : ℂ) / 2) with hC₁
  have hC₁0 : C₁ ≠ 0 := prod_ne_zero_iff.2 fun κ _ => by
    rw [Complex.cpow_ne_zero_iff]
    left
    exact div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.2 (half_pos (hp κ)).ne')
  refine ⟨C₁ * Complex.exp ((1 / 2 * ∑ q, J' q q : ℝ) : ℂ), mul_ne_zero hC₁0 (Complex.exp_ne_zero _),
    fun h => ?_⟩
  -- the sum of spins seen by the Gaussian vector `κ`
  set T : (P → Sph m) → K → ES m := fun s κ => ∑ q, M κ q • (s q : ES m) with hT
  have hTn : ∀ s κ, ‖T s κ‖ ≤ ∑ q, |M κ q| := by
    intro s κ
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖(s q : ES m)‖ = 1 := by simp
    rw [this, mul_one]
  have hTc : ∀ κ, Continuous fun s => T s κ := fun κ => by
    simp only [hT]; fun_prop
  -- the exponent
  have hexp : ∀ (χ : K → ES m) (s : P → Sph m),
      ∑ q, dot (fun j => ((∑ κ, M κ q * χ κ j : ℝ) : ℂ) + h q j) (cvec (s q)) =
        ((∑ κ, inner ℝ (T s κ) (χ κ) : ℝ) : ℂ) + ∑ q, dot (h q) (cvec (s q)) := by
    intro χ s
    have h1 : ∀ q, dot (fun j => ((∑ κ, M κ q * χ κ j : ℝ) : ℂ) + h q j) (cvec (s q)) =
        ((∑ κ, M κ q * inner ℝ (s q : ES m) (χ κ) : ℝ) : ℂ) + dot (h q) (cvec (s q)) := by
      intro q
      simp only [dot, add_mul, sum_add_distrib]
      congr 1
      simp only [cvec_co, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1
      simp only [sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun κ _ => sum_congr rfl fun j _ => by rw [mul_assoc]; rfl
    simp only [h1, sum_add_distrib]
    congr 1
    rw [← Complex.ofReal_sum]; congr 1
    rw [sum_comm]
    refine sum_congr rfl fun κ _ => ?_
    simp only [hT, sum_inner, inner_smul_left, conj_trivial]
  set F : (K → ES m) → (P → Sph m) → ℂ := fun χ s =>
    Complex.exp ((-∑ κ, p κ / 2 * ‖χ κ‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (((∑ κ, inner ℝ (T s κ) (χ κ) : ℝ) : ℂ) + ∑ q, dot (h q) (cvec (s q))) with hF
  have hdc : Continuous fun s : P → Sph m => ∑ q, dot (h q) (cvec (s q)) :=
    continuous_finsetSum _ fun q _ => continuous_dot _ q
  have hFc : Continuous fun z : (K → ES m) × (P → Sph m) => F z.1 z.2 := by
    simp only [hF]
    have c1 : Continuous fun z : (K → ES m) × (P → Sph m) => ∑ q, dot (h q) (cvec (z.2 q)) :=
      hdc.comp continuous_snd
    have c2 : ∀ κ, Continuous fun z : (K → ES m) × (P → Sph m) => T z.2 κ := fun κ =>
      (hTc κ).comp continuous_snd
    have c3 : Continuous fun z : (K → ES m) × (P → Sph m) => ∑ κ, inner ℝ (T z.2 κ) (z.1 κ) :=
      continuous_finsetSum _ fun κ _ => (c2 κ).inner (by fun_prop)
    have c4 : Continuous fun z : (K → ES m) × (P → Sph m) => -∑ κ, p κ / 2 * ‖z.1 κ‖ ^ 2 := by fun_prop
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp c4)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c3).add c1))
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Complex.continuous_exp.comp hdc).continuousOn
  -- domination
  have hdom : Integrable fun χ : K → ES m => ∏ κ, (Real.exp ((∑ q, |M κ q|) ^ 2 / p κ) *
      Real.exp (-(p κ / 4) * ‖χ κ‖ ^ 2)) :=
    Integrable.fintype_prod (f := fun κ (x : ES m) => Real.exp ((∑ q, |M κ q|) ^ 2 / p κ) *
      Real.exp (-(p κ / 4) * ‖x‖ ^ 2)) fun κ => (gauss_int (by have := hp κ; positivity)).const_mul _
  have hbound : ∀ χ s, ‖F χ s‖ ≤ (∏ κ, (Real.exp ((∑ q, |M κ q|) ^ 2 / p κ) *
      Real.exp (-(p κ / 4) * ‖χ κ‖ ^ 2))) * H := by
    intro χ s
    simp only [hF]
    rw [Complex.exp_add, ← mul_assoc, norm_mul]
    refine mul_le_mul ?_ (hH s trivial) (norm_nonneg _) (prod_nonneg fun _ _ => by positivity)
    rw [← Complex.exp_add, ← Complex.ofReal_add, Complex.norm_exp, Complex.ofReal_re,
      ← sum_neg_distrib, ← sum_add_distrib, Real.exp_sum]
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun κ _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := (real_inner_le_norm (T s κ) (χ κ)).trans
      (mul_le_mul_of_nonneg_right (hTn s κ) (norm_nonneg _))
    set c := ∑ q, |M κ q|
    have hpκ := hp κ
    have h2 : 0 ≤ (p κ / 2 * ‖χ κ‖ - c) ^ 2 / p κ := by positivity
    have h3 : (p κ / 2 * ‖χ κ‖ - c) ^ 2 / p κ = p κ / 4 * ‖χ κ‖ ^ 2 - c * ‖χ κ‖ + c ^ 2 / p κ := by
      field_simp; ring
    linarith
  have hint : Integrable (Function.uncurry F)
      ((volume : Measure (K → ES m)).prod (Measure.pi fun _ : P => sigma m)) := by
    refine Integrable.mono' ((hdom.mul_const H).comp_fst (Measure.pi fun _ : P => sigma m))
      hFc.aestronglyMeasurable (Eventually.of_forall fun z => hbound z.1 z.2)
  have hL : ∫ χ : K → ES m, Complex.exp ((-∑ κ, p κ / 2 * ‖χ κ‖ ^ 2 : ℝ) : ℂ) *
        ∏ q, phiC (fun j => ((∑ κ, M κ q * χ κ j : ℝ) : ℂ) + h q j) =
      ∫ χ : K → ES m, ∫ s, F χ s ∂(Measure.pi fun _ : P => sigma m) := by
    congr 1; funext χ
    rw [prod_phiC, ← integral_const_mul]
    congr 1; funext s
    rw [hexp]
  rw [hL, integral_integral_swap hint, Zrot_def, ← integral_const_mul]
  congr 1; funext s
  -- the Gaussian integral
  have h1 : ∀ χ, F χ s = Complex.exp (∑ q, dot (h q) (cvec (s q))) *
      ∏ κ, Complex.exp (-((p κ / 2 : ℝ) : ℂ) * ‖χ κ‖ ^ 2 + 1 * ((inner ℝ (T s κ) (χ κ) : ℝ) : ℂ)) := by
    intro χ
    simp only [hF]
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [sum_add_distrib]; push_cast
    simp only [neg_mul, sum_neg_distrib, one_mul]; ring
  simp only [h1]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (fun κ (x : ES m) =>
    Complex.exp (-((p κ / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + 1 * ((inner ℝ (T s κ) x : ℝ) : ℂ)))]
  have h2 : ∀ κ, ∫ x : ES m, Complex.exp (-((p κ / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 +
      1 * ((inner ℝ (T s κ) x : ℝ) : ℂ)) =
      ((Real.pi : ℂ) / ((p κ / 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ (ES m) : ℂ) / 2) *
        Complex.exp ((‖T s κ‖ ^ 2 / (2 * p κ) : ℝ) : ℂ) := by
    intro κ
    have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ES m) (b := ((p κ / 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; exact half_pos (hp κ)) 1 (T s κ)
    rw [this]; congr 2; push_cast; ring
  simp only [h2, prod_mul_distrib]
  rw [← hC₁, ← Complex.exp_sum]
  -- the quadratic form
  have h3 : ∑ κ, ‖T s κ‖ ^ 2 / (2 * p κ) = 1 / 2 * ∑ q, J' q q +
      1 / 2 * ∑ q, ∑ q', (if q = q' then 0 else J' q q' * ∑ j, co (s q) j * co (s q') j) := by
    have e1 : ∀ κ, ‖T s κ‖ ^ 2 = ∑ q, ∑ q', M κ q * M κ q' * ∑ j, co (s q) j * co (s q') j := by
      intro κ
      rw [← real_inner_self_eq_norm_sq]
      simp only [hT, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine sum_congr rfl fun q _ => ?_
      try rw [mul_sum]
      refine sum_congr rfl fun q' _ => ?_
      rw [← mul_assoc]; congr 1
      try simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      try exact sum_congr rfl fun j _ => mul_comm _ _
    have e2 : ∀ q, ∑ q', J' q q' * ∑ j, co (s q) j * co (s q') j = J' q q +
        ∑ q', (if q = q' then 0 else J' q q' * ∑ j, co (s q) j * co (s q') j) := by
      intro q
      have e3 : ∀ q', J' q q' * ∑ j, co (s q) j * co (s q') j = (if q = q' then J' q q else 0) +
          (if q = q' then 0 else J' q q' * ∑ j, co (s q) j * co (s q') j) := by
        intro q'
        split_ifs with hq
        · subst hq
          have := co_sq (s q); simp only [pow_two] at this; rw [this]; ring
        · ring
      rw [sum_congr rfl fun q' _ => e3 q', sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)]
    rw [← mul_add, ← sum_add_distrib, ← sum_congr rfl fun q _ => e2 q]
    simp only [e1, hJ', mul_sum, sum_mul, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun κ _ => ?_
    have := (hp κ).ne'
    field_simp
  rw [← Complex.ofReal_sum, h3]
  have h4 : ((1 / 2 * ∑ q, ∑ q', (if q = q' then 0 else J' q q' * ∑ j, co (s q) j * co (s q') j) : ℝ) : ℂ) =
      1 / 2 * ∑ q, ∑ q', (if q = q' then 0 else J' q q' * dot (cvec (s q)) (cvec (s q'))) := by
    push_cast; congr 1
    refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
    split_ifs <;> simp [dot, cvec_co]
  rw [Ec, ← h4, Complex.ofReal_add, Complex.exp_add, Complex.exp_add]
  ring

end LeeYang
