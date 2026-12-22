import LeeYang.Flat

/-! The boundary inequality at a boundary point `i c (1, n)`, `c > 0`, `|n| = 1`. -/

open MvPolynomial Finset Filter Topology

namespace LeeYang

variable {m : ℕ}

theorem line_derivative_eval (g : MvPolynomial (Option (Fin m)) ℂ) (v w : Option (Fin m) → ℂ)
    (t : ℂ) : (line g v w).derivative.eval t = D1 g (v + t • w) w := by
  rw [line, curve, derivative_aeval, Polynomial.eval_finsetSum, D1]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, coord_deriv, eval_aeval_poly]
  simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, map_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm]; congr 3; funext i; simp [mul_comm]

/-- The null vector `(1, n)`. -/
noncomputable def nu (n : Fin m → ℝ) : Option (Fin m) → ℂ := fun o => o.elim 1 (fun j => (n j : ℂ))

theorem closed_nu (n : Fin m → ℝ) (hn : ∑ j, n j ^ 2 = 1) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ClosedIm (ζ • nu n) := by
  refine ⟨by simpa [nu] using hζ, ?_⟩
  simp only [nu, Pi.smul_apply, Option.elim, smul_eq_mul, Complex.im_mul_ofReal, mul_pow,
    ← mul_sum, hn, mul_one, le_refl]

theorem null_line (g : MvPolynomial (Option (Fin m)) ℂ) (hz : ∀ v ∈ Tube m, eval v g ≠ 0)
    (n : Fin m → ℝ) (hn : ∑ j, n j ^ 2 = 1) (z : ℂ) (hzim : 0 < z.im)
    (h0 : eval (z • nu n) g = 0) (ζ : ℂ) : eval (ζ • nu n) g = 0 := by
  let f : ℝ → Polynomial ℂ := fun ε => line g ((ε : ℂ) • Complex.I • E0 m) (nu n)
  refine limit_zero (l := 𝓝[>] (0 : ℝ)) f g.totalDegree (fun ε => line_natDegree _ _ _)
    (fun ζ => eval (ζ • nu n) g) (fun ζ => ?_) z hzim ?_ h0 ζ
  · have h := tendsto_scaled (curve g (ζ • nu n) (Complex.I • E0 m) 0) 0 (by simp)
    rw [curve_coeff_zero] at h
    refine h.congr fun ε => ?_
    simp only [f, line_eval, curve_eval, pow_zero, inv_one, one_mul, smul_zero, add_zero]
    rw [add_comm]
  · filter_upwards [self_mem_nhdsWithin] with ε hε ζ hζ
    have hε' : (0 : ℝ) < ε := hε
    have hζ' : 0 < ζ.im := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      have := (Complex.abs_im_le_norm (ζ - z)).trans_lt hζ
      rw [Complex.sub_im, abs_lt] at this; linarith [this.1]
    simp only [f, line_eval]
    refine hz _ ?_
    rw [add_comm]
    refine tube_of_closed (closed_nu n hn hζ'.le) ?_
    rw [smul_smul]; exact E0_mem (by simpa using hε')

theorem null_deriv_zero_free (g : MvPolynomial (Option (Fin m)) ℂ)
    (hz : ∀ v ∈ Tube m, eval v g ≠ 0) (n : Fin m → ℝ) (hn : ∑ j, n j ^ 2 = 1)
    (h0 : ∀ ζ : ℂ, eval (ζ • nu n) g = 0) (z : ℂ)
    (hz1 : eval (z • nu n) (pderiv none g) ≠ 0) (ζ : ℂ) (hζ : 0 < ζ.im) :
    eval (ζ • nu n) (pderiv none g) ≠ 0 := by
  intro hcon
  let f : ℝ → Polynomial ℂ := fun ε =>
    Polynomial.C (((ε : ℂ) ^ 1)⁻¹) * line g ((ε : ℂ) • Complex.I • E0 m) (nu n)
  have key := limit_zero (l := 𝓝[>] (0 : ℝ)) f g.totalDegree
    (fun ε => (Polynomial.natDegree_C_mul_le _ _).trans (line_natDegree _ _ _))
    (fun ζ => Complex.I * eval (ζ • nu n) (pderiv none g)) (fun ζ => by
      have h := tendsto_scaled (curve g (ζ • nu n) (Complex.I • E0 m) 0) 1 (by
        intro j hj
        interval_cases j
        rw [curve_coeff_zero, h0])
      rw [curve_coeff_one, D1_smul, D1_E0] at h
      refine h.congr fun ε => ?_
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval, curve_eval, smul_zero,
        add_zero]
      rw [add_comm]) ζ hζ (by
      filter_upwards [self_mem_nhdsWithin] with ε hε ξ hξ
      have hε' : (0 : ℝ) < ε := hε
      have hξ' : 0 < ξ.im := by
        rw [Metric.mem_ball, dist_eq_norm] at hξ
        have := (Complex.abs_im_le_norm (ξ - ζ)).trans_lt hξ
        rw [Complex.sub_im, abs_lt] at this; linarith [this.1]
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval]
      refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hε'.ne'))) (hz _ ?_)
      rw [add_comm]
      refine tube_of_closed (closed_nu n hn hξ'.le) ?_
      rw [smul_smul]; exact E0_mem (by simpa using hε')) (by simp [hcon])
  exact hz1 (by simpa using key z)

theorem null_first_order (g : MvPolynomial (Option (Fin m)) ℂ)
    (hz : ∀ v ∈ Tube m, eval v g ≠ 0) (n : Fin m → ℝ) (hn : ∑ j, n j ^ 2 = 1) (c : ℝ)
    (hc : 0 < c) (h0 : eval ((c * Complex.I) • nu n) g = 0) (x : Option (Fin m) → ℝ)
    (hx : x none = ∑ j, n j * x (some j)) :
    D1 g ((c * Complex.I) • nu n) (fun a => (x a : ℂ)) = 0 := by
  set v := ((c : ℂ) * Complex.I) • nu n with hv
  set X : Option (Fin m) → ℂ := fun a => (x a : ℂ) with hX
  set C := eval v (pderiv none g) with hC
  by_contra hℓ
  set ℓ := D1 g v X with hℓdef
  set z₀ : ℂ := -(Complex.I * C) / ℓ with hz₀
  set R : ℝ := ‖z₀‖ + 1 with hR
  set K : ℝ := ∑ j, x (some j) ^ 2 with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 < R := by positivity
  let f : ℝ → Polynomial ℂ := fun ε =>
    Polynomial.C (((ε : ℂ) ^ 1)⁻¹) * line g (v + (ε : ℂ) • Complex.I • E0 m) ((ε : ℂ) • X)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (R ^ 2 * K) < 2 * c := by
    have : Tendsto (fun ε : ℝ => ε * (R ^ 2 * K)) (𝓝[>] 0) (𝓝 (0 * (R ^ 2 * K))) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const (by linarith)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (R * |x none|) < c := by
    have : Tendsto (fun ε : ℝ => ε * (R * |x none|)) (𝓝[>] 0) (𝓝 (0 * (R * |x none|))) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const (by linarith)
  have key := limit_zero (l := 𝓝[>] (0 : ℝ)) f g.totalDegree
    (fun ε => (Polynomial.natDegree_C_mul_le _ _).trans (line_natDegree _ _ _))
    (fun ζ => Complex.I * C + ζ * ℓ) (fun ζ => by
      have h := tendsto_scaled (curve g v (Complex.I • E0 m + ζ • X) 0) 1 (by
        intro j hj
        interval_cases j
        rw [curve_coeff_zero, h0])
      rw [curve_coeff_one, D1_add, D1_smul, D1_E0, D1_smul] at h
      refine h.congr fun ε => ?_
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval, curve_eval, smul_zero,
        add_zero]
      rw [smul_add, smul_comm (ε : ℂ) ζ, add_assoc]) z₀ one_pos (by
      filter_upwards [self_mem_nhdsWithin, ev1, ev2] with ε hε h1 h2 ζ hζ
      have hε' : (0 : ℝ) < ε := hε
      have hs : |ζ.im| ≤ R := by
        rw [Metric.mem_ball, dist_eq_norm] at hζ
        have h3 := norm_add_le (ζ - z₀) z₀
        rw [sub_add_cancel] at h3
        exact (Complex.abs_im_le_norm ζ).trans (by rw [hR]; linarith)
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval]
      refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hε'.ne'))) (hz _ ?_)
      set s := ζ.im with hsdef
      have e0 : ((v + (ε : ℂ) • Complex.I • E0 m + ζ • (ε : ℂ) • X) none).im
          = c + ε + ε * (s * x none) := by
        simp [hv, hX, nu]; ring
      have ej : ∀ j, ((v + (ε : ℂ) • Complex.I • E0 m + ζ • (ε : ℂ) • X) (some j)).im
          = c * n j + ε * (s * x (some j)) := by
        intro j; simp [hv, hX, nu]; ring
      have hsx : |s * x none| ≤ R * |x none| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have hs2 : s ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      refine ⟨?_, ?_⟩
      · rw [e0]
        have := (abs_le.1 hsx).1
        nlinarith
      · rw [e0]
        simp only [ej]
        have : ∑ j, (c * n j + ε * (s * x (some j))) ^ 2 =
            c ^ 2 + 2 * c * ε * s * x none + ε ^ 2 * s ^ 2 * K := by
          have h5 : ∀ j, (c * n j + ε * (s * x (some j))) ^ 2 = c ^ 2 * n j ^ 2 +
            2 * c * ε * s * (n j * x (some j)) + ε ^ 2 * s ^ 2 * x (some j) ^ 2 := fun j => by ring
          rw [sum_congr rfl fun j _ => h5 j, sum_add_distrib, sum_add_distrib, ← mul_sum,
            ← mul_sum, ← mul_sum, hn, ← hx, hK, mul_one]
        rw [this]
        have h6 : ε * (s ^ 2 * K) ≤ ε * (R ^ 2 * K) := by gcongr
        have h7 : 0 ≤ ε ^ 2 * (1 + s * x none) ^ 2 := by positivity
        have h8 : 0 < ε * (2 * c - ε * (s ^ 2 * K)) := mul_pos hε' (by linarith)
        nlinarith) (by simp only [hz₀]; field_simp; ring)
  have k0 := key 0
  have k1 := key 1
  simp only [zero_mul, add_zero, one_mul] at k0 k1
  rw [k0, zero_add] at k1
  exact hℓ k1

theorem flat_null (g : MvPolynomial (Option (Fin m)) ℂ) (hz : ∀ v ∈ Tube m, eval v g ≠ 0)
    (n : Fin m → ℝ) (hn : ∑ j, n j ^ 2 = 1) (c : ℝ) (hc : 0 < c)
    (h0 : eval ((c * Complex.I) • nu n) g = 0)
    (h1 : ∃ i, eval ((c * Complex.I) • nu n) (pderiv i g) ≠ 0) :
    eval ((c * Complex.I) • nu n) (pderiv none g) ≠ 0 ∧
    D1 g ((c * Complex.I) • nu n) ((c * Complex.I) • nu n) = 0 ∧
    0 ≤ (eval ((c * Complex.I) • nu n) (box g) /
      eval ((c * Complex.I) • nu n) (pderiv none g)).im := by
  classical
  have hzim : 0 < ((c : ℂ) * Complex.I).im := by simpa using hc
  have hfirst := null_first_order g hz n hn c hc h0
  set v := ((c : ℂ) * Complex.I) • nu n with hv
  set C := eval v (pderiv none g) with hCdef
  let y : Fin m → Option (Fin m) → ℝ := fun j o => o.elim (n j) (Pi.single j 1)
  have hy : ∀ j, y j none = ∑ k, n k * y j (some k) := by
    intro j; simp [y, Pi.single_apply]
  have hyv : ∀ j, (fun a => (y j a : ℂ)) = (n j : ℂ) • E0 m + Pi.single (some j) 1 := by
    intro j; funext a
    cases a with
    | none => simp [y]
    | some k => simp [y, Pi.single_apply, apply_ite]
  have hpart : ∀ j, eval v (pderiv (some j) g) = -(n j * C) := by
    intro j
    have := hfirst (y j) (hy j)
    rw [hyv, D1_add, D1_smul, D1_E0, D1_single] at this
    linear_combination this
  have hC : C ≠ 0 := by
    intro hC0
    obtain ⟨i, hi⟩ := h1
    cases i with
    | none => exact hi hC0
    | some j => exact hi (by rw [hpart, hC0]; simp)
  have hnull := null_line g hz n hn _ hzim h0
  refine ⟨hC, ?_, ?_⟩
  · rw [hv, D1_smul, ← hv]
    have : D1 g v (nu n) = C + ∑ j, (n j : ℂ) * eval v (pderiv (some j) g) := by
      rw [D1, Fintype.sum_option]; simp [nu, hCdef]
    rw [this, sum_congr rfl fun j _ => by rw [hpart j]]
    have h2 : ∑ j, (n j : ℂ) * -(n j * C) = -C := by
      have h3 : ((∑ j, n j ^ 2 : ℝ) : ℂ) = 1 := by rw [hn]; simp
      push_cast at h3
      calc ∑ j, (n j : ℂ) * -(n j * C) = -((∑ j, (n j : ℂ) ^ 2) * C) := by
            rw [sum_mul, ← sum_neg_distrib]; refine sum_congr rfl fun j _ => by ring
        _ = -C := by rw [h3, one_mul]
    rw [h2]; ring
  · -- second-order inequalities along `(n_j, e_j)`
    have hsec : ∀ j, 0 ≤ (D2 g v (fun a => (y j a : ℂ)) (fun a => (y j a : ℂ)) / C).im := fun j =>
      second_order g hz v (closed_nu n hn hzim.le) h0 (y j) (hfirst (y j) (hy j)) hC
    -- logarithmic derivative along the null line
    have hlog := im_logDeriv_nonpos (line (pderiv none g) 0 (nu n)) (fun ζ hζ => by
      rw [line_eval, zero_add]
      exact null_deriv_zero_free g hz n hn hnull _ hC ζ hζ) ((c : ℂ) * Complex.I) hzim.le (by
      rw [line_eval, zero_add]; exact hC)
    rw [line_derivative_eval, line_eval, zero_add, ← hv, ← hCdef] at hlog
    have e1 : D1 (pderiv none g) v (nu n) = eval v (pderiv none (pderiv none g)) +
        ∑ j, (n j : ℂ) * eval v (pderiv (some j) (pderiv none g)) := by
      rw [D1, Fintype.sum_option]; simp [nu]
    have e2 : ∀ j, D2 g v (fun a => (y j a : ℂ)) (fun a => (y j a : ℂ)) =
        (n j : ℂ) ^ 2 * eval v (pderiv none (pderiv none g)) +
        2 * ((n j : ℂ) * eval v (pderiv (some j) (pderiv none g))) +
        eval v (pderiv (some j) (pderiv (some j) g)) := by
      intro j
      rw [hyv, D2_add_left, D2_add_right, D2_add_right, D2_smul_left, D2_smul_right, D2_smul_left,
        D2_smul_right, E0, D2_single, D2_single, D2_single, D2_single,
        pderiv_comm none (some j) g]
      ring
    have e3 : eval v (box g) = ∑ j, D2 g v (fun a => (y j a : ℂ)) (fun a => (y j a : ℂ))
        - 2 * D1 (pderiv none g) v (nu n) := by
      have h3 : ((∑ j, n j ^ 2 : ℝ) : ℂ) = 1 := by rw [hn]; simp
      push_cast at h3
      rw [sum_congr rfl fun j _ => e2 j, sum_add_distrib, sum_add_distrib, ← sum_mul, h3,
        ← mul_sum, e1, box, map_add, map_neg, map_sum]
      ring
    rw [e3, sub_div, Complex.sub_im, sum_div, Complex.im_sum, mul_div_assoc,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    have := sum_nonneg fun j (_ : j ∈ univ) => hsec j
    linarith

end LeeYang
