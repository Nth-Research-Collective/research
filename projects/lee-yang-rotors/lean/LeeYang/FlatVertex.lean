import LeeYang.Flat

/-! The boundary inequality at a vertex of the tube (a real point). -/

open MvPolynomial Finset Filter Topology

namespace LeeYang

variable {m : ℕ}

theorem quad_eq_im (g : MvPolynomial (Option (Fin m)) ℂ) (v : Option (Fin m) → ℂ) (C : ℂ)
    (x : Option (Fin m) → ℝ) :
    quad (fun a b => (eval v (pderiv a (pderiv b g)) / C).im) x =
      (D2 g v (fun a => (x a : ℂ)) (fun a => (x a : ℂ)) / C).im := by
  rw [quad, D2, sum_div, Complex.im_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div, Complex.im_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_div_assoc, show (x a : ℂ) * (x b : ℂ) = ((x a * x b : ℝ) : ℂ) by push_cast; ring,
    Complex.im_ofReal_mul]

theorem D1_option (g : MvPolynomial (Option (Fin m)) ℂ) (v w : Option (Fin m) → ℂ) :
    D1 g v w = w none * eval v (pderiv none g) +
      ∑ j, w (some j) * eval v (pderiv (some j) g) := by
  rw [D1, Fintype.sum_option]

theorem box_div_im (g : MvPolynomial (Option (Fin m)) ℂ) (v : Option (Fin m) → ℂ) (C : ℂ) :
    (eval v (box g) / C).im = ∑ j, (eval v (pderiv (some j) (pderiv (some j) g)) / C).im
      - (eval v (pderiv none (pderiv none g)) / C).im := by
  rw [box, map_add, map_neg, map_sum, add_div, Complex.add_im, sum_div, Complex.im_sum, neg_div,
    Complex.neg_im]
  ring

theorem flat_vertex (g : MvPolynomial (Option (Fin m)) ℂ) (hz : ∀ v ∈ Tube m, eval v g ≠ 0)
    (h0 : eval 0 g = 0) (h1 : ∃ i, eval 0 (pderiv i g) ≠ 0) :
    eval 0 (pderiv none g) ≠ 0 ∧ 0 ≤ (eval 0 (box g) / eval 0 (pderiv none g)).im := by
  classical
  have hfirst := first_order_vertex g hz h0 h1
  have hC : eval 0 (pderiv none g) ≠ 0 := by
    have := hfirst (Complex.I • E0 m) (E0_mem (by simp))
    rw [D1_smul, D1_E0] at this
    exact right_ne_zero_of_mul this
  refine ⟨hC, ?_⟩
  set C := eval 0 (pderiv none g) with hCdef
  set ω : Fin m → ℂ := fun j => eval 0 (pderiv (some j) g) / C with hω
  have hD : ∀ w, D1 g 0 w = C * (w none + ∑ j, w (some j) * ω j) := by
    intro w
    rw [D1_option, mul_add, mul_sum, mul_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [hω]; field_simp
  have hreal : ∀ j, (ω j).im = 0 := by
    intro j
    by_contra hβ
    set β := (ω j).im with hβdef
    let w : Option (Fin m) → ℂ := fun o => o.elim ((β : ℂ) * ω j) (Pi.single j (-(β : ℂ)))
    refine hfirst w ⟨?_, ?_⟩ ?_
    · simp only [w, Option.elim, Complex.im_ofReal_mul, ← hβdef]
      exact mul_self_pos.2 hβ
    · have : ∀ k, (w (some k)).im = 0 := by
        intro k
        simp only [w, Option.elim, Pi.single_apply]
        split_ifs <;> simp
      simp only [this]
      simp only [w, Option.elim, Complex.im_ofReal_mul, ← hβdef]
      have := mul_self_pos.2 hβ
      simp; positivity
    · rw [hD]
      simp [w, Pi.single_apply]
  set u : Fin m → ℝ := fun j => (ω j).re with hu
  have hωu : ∀ j, ω j = (u j : ℂ) := fun j => Complex.ext rfl (by simp [hreal j])
  have hW : ∑ j, u j ^ 2 ≤ 1 := by
    by_contra hW
    push Not at hW
    set W := ∑ j, u j ^ 2 with hWdef
    let w : Option (Fin m) → ℂ := fun o => o.elim ((W : ℂ) * Complex.I)
      (fun j => (((-u j : ℝ)) : ℂ) * Complex.I)
    refine hfirst w ⟨?_, ?_⟩ ?_
    · simp only [w, Option.elim, Complex.im_ofReal_mul, Complex.I_im]; linarith
    · simp only [w, Option.elim, Complex.im_ofReal_mul, Complex.I_im, mul_one, neg_sq]
      rw [← hWdef]; nlinarith
    · rw [hD]
      have : ∑ j, w (some j) * ω j = -((W : ℂ) * Complex.I) := by
        rw [hWdef]; push_cast; rw [sum_mul, ← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [w, Option.elim, hωu j]; push_cast; ring
      rw [this]; simp [w]
  rw [box_div_im]
  refine lorentz_trace (fun a b => (eval 0 (pderiv a (pderiv b g)) / C).im) (fun j => -u j)
    (by simpa using hW) ?_ ?_
  · -- forward cone
    intro x hx hx0
    rw [quad_eq_im]
    set X : Option (Fin m) → ℂ := fun a => (x a : ℂ) with hX
    set p : ℝ := x none + ∑ j, x (some j) * u j with hp
    have hppos : 0 < p := by
      have h2 : (∑ j, x (some j) * u j) ^ 2 ≤ (∑ j, x (some j) ^ 2) * ∑ j, u j ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      have h3 : 0 ≤ ∑ j, x (some j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h4 : (∑ j, x (some j) * u j) ^ 2 < x none ^ 2 := by nlinarith
      have h5 := abs_lt_of_sq_lt_sq h4 hx0.le
      rw [abs_lt] at h5; linarith [h5.1]
    have hℓ : D1 g 0 X = C * (p : ℂ) := by
      rw [hD, hp]; push_cast; simp only [hX, hωu]
    set k := line g 0 X with hk
    have hk0 : k.coeff 0 = 0 := by rw [hk, line, curve_coeff_zero, h0]
    have hkX : k = k.divX * Polynomial.X := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add k, hk0]
      simp
    have hkz : ∀ t : ℂ, 0 < t.im → k.divX.eval t ≠ 0 := by
      intro t ht hcon
      refine hz (0 + t • X) ?_ ?_
      · rw [zero_add]
        refine ⟨?_, ?_⟩
        · simpa [hX] using mul_pos ht hx0
        · simp only [hX, Pi.smul_apply, smul_eq_mul, Complex.im_mul_ofReal, mul_pow, ← mul_sum]
          exact mul_lt_mul_of_pos_left hx (by positivity)
      · rw [← line_eval, ← hk, hkX, Polynomial.eval_mul, hcon, zero_mul]
    have e0 : k.divX.eval 0 = C * (p : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, hk, line, curve_coeff_one, hℓ]
    have e1 : k.divX.derivative.eval 0 = D2 g 0 X X / 2 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_divX,
        hk, line, curve_coeff_two]
      simp [D1]
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hppos.ne'
    have h6 := im_logDeriv_nonpos k.divX hkz 0 (by simp) (by rw [e0]; exact mul_ne_zero hC hpc)
    rw [e0, e1] at h6
    have h7 : D2 g 0 X X / C = ((2 * p : ℝ) : ℂ) * (D2 g 0 X X / 2 / (C * (p : ℂ))) := by
      push_cast; field_simp
    rw [h7, Complex.im_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h6
  · intro x hx
    rw [quad_eq_im]
    refine second_order g hz 0 ⟨by simp, by simp⟩ h0 x ?_ hC
    rw [hD, hx]
    simp only [hωu]
    push_cast
    rw [← sum_add_distrib]
    rw [sum_eq_zero fun j _ => by ring, mul_zero]

end LeeYang
