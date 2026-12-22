import LeeYang.UniPoly
import LeeYang.Jet
import LeeYang.LorentzTrace

/-! The boundary inequality in flat Minkowski coordinates.  If a polynomial has no zeros in the
forward tube `ℝ^{1,m} + i V₊` and has a simple zero at a boundary point `i c (1, n)`, then its
wave operator divided by its time derivative has non-negative imaginary part there. -/

open MvPolynomial Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LeeYang

variable {m : ℕ}

/-- The forward tube over the open light cone of `ℝ^{1,m}`; `none` is the time coordinate. -/
def Tube (m : ℕ) : Set (Option (Fin m) → ℂ) :=
  {v | 0 < (v none).im ∧ ∑ j, (v (some j)).im ^ 2 < (v none).im ^ 2}

/-- The wave operator `-∂₀² + ∑ⱼ ∂ⱼ²`. -/
noncomputable def box (g : MvPolynomial (Option (Fin m)) ℂ) : MvPolynomial (Option (Fin m)) ℂ :=
  -pderiv none (pderiv none g) + ∑ j, pderiv (some j) (pderiv (some j) g)

/-- The unit time vector. -/
noncomputable def E0 (m : ℕ) : Option (Fin m) → ℂ := Pi.single none 1

@[simp] theorem E0_none : E0 m none = 1 := by simp [E0]
@[simp] theorem E0_some (j : Fin m) : E0 m (some j) = 0 := by simp [E0]

theorem D1_E0 (g : MvPolynomial (Option (Fin m)) ℂ) (v : Option (Fin m) → ℂ) :
    D1 g v (E0 m) = eval v (pderiv none g) := D1_single g v none

/-- The sum of a vector of the closed cone and one of the open cone is in the open cone. -/
theorem cone_add (a0 b0 : ℝ) (a b : Fin m → ℝ) (ha0 : 0 ≤ a0) (ha : ∑ j, a j ^ 2 ≤ a0 ^ 2)
    (hb0 : 0 < b0) (hb : ∑ j, b j ^ 2 < b0 ^ 2) :
    ∑ j, (a j + b j) ^ 2 < (a0 + b0) ^ 2 := by
  have h1 : (∑ j, a j * b j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, b j ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : (∑ j, a j * b j) ^ 2 ≤ (a0 * b0) ^ 2 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul ha hb.le (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have h3 : ∑ j, a j * b j ≤ a0 * b0 := le_of_sq_le_sq h2 (by positivity)
  have h4 : ∑ j, (a j + b j) ^ 2 = ∑ j, a j ^ 2 + 2 * ∑ j, a j * b j + ∑ j, b j ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; congr; ext; ring
  rw [h4]; nlinarith

/-- `v` has imaginary part in the closed forward cone. -/
def ClosedIm (v : Option (Fin m) → ℂ) : Prop :=
  0 ≤ (v none).im ∧ ∑ j, (v (some j)).im ^ 2 ≤ (v none).im ^ 2

theorem tube_of_closed {v w : Option (Fin m) → ℂ} (hv : ClosedIm v) (hw : w ∈ Tube m) :
    v + w ∈ Tube m := by
  refine ⟨?_, ?_⟩
  · have := hv.1; have := hw.1; simp only [Pi.add_apply, Complex.add_im]; linarith
  · simpa using cone_add _ _ _ _ hv.1 hv.2 hw.1 hw.2

theorem smul_mem_tube {v : Option (Fin m) → ℂ} (hv : v ∈ Tube m) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) • v ∈ Tube m := by
  refine ⟨?_, ?_⟩
  · simpa using mul_pos ht hv.1
  · have := hv.2
    simp only [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, mul_pow,
      ← mul_sum]
    exact mul_lt_mul_of_pos_left this (by positivity)

theorem E0_mem {ζ : ℂ} (h : 0 < ζ.im) : ζ • E0 m ∈ Tube m := by
  refine ⟨by simpa using h, ?_⟩
  simpa using pow_pos h 2

theorem isOpen_tube : IsOpen (Tube m) := by
  apply IsOpen.and
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem closedIm_add_real {v : Option (Fin m) → ℂ} (hv : ClosedIm v) (x : Option (Fin m) → ℝ)
    (ε : ℝ) : ClosedIm (v + (ε : ℂ) • fun a => (x a : ℂ)) := by
  simpa [ClosedIm] using hv

/-- Second-order inequality along real directions annihilated by the differential. -/
theorem second_order (g : MvPolynomial (Option (Fin m)) ℂ) (hz : ∀ v ∈ Tube m, eval v g ≠ 0)
    (v : Option (Fin m) → ℂ) (hv : ClosedIm v) (h0 : eval v g = 0) (x : Option (Fin m) → ℝ)
    (hx : D1 g v (fun a => (x a : ℂ)) = 0) (hC : eval v (pderiv none g) ≠ 0) :
    0 ≤ (D2 g v (fun a => (x a : ℂ)) (fun a => (x a : ℂ)) / eval v (pderiv none g)).im := by
  set X : Option (Fin m) → ℂ := fun a => (x a : ℂ) with hX
  set C := eval v (pderiv none g) with hCdef
  set S := D2 g v X X with hS
  by_contra hneg
  push Not at hneg
  set ζ₀ : ℂ := -(S / C) / 2 with hζ₀
  have hζim : 0 < ζ₀.im := by
    have : ζ₀.im = -(S / C).im / 2 := by
      rw [hζ₀, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.neg_im]
    rw [this]; linarith
  let f : ℝ → Polynomial ℂ := fun ε =>
    Polynomial.C (((ε : ℂ) ^ 2)⁻¹) * line g (v + (ε : ℂ) • X) (((ε : ℂ) ^ 2) • E0 m)
  have key := limit_zero (l := 𝓝[>] (0 : ℝ)) f g.totalDegree
    (fun ε => (Polynomial.natDegree_C_mul_le _ _).trans (line_natDegree _ _ _))
    (fun ζ => ζ * C + S / 2) (fun ζ => by
      have h := tendsto_scaled (curve g v X (ζ • E0 m)) 2 (by
        intro j hj
        interval_cases j
        · rw [curve_coeff_zero, h0]
        · rw [curve_coeff_one, hx])
      rw [curve_coeff_two, D1_smul, D1_E0] at h
      refine h.congr fun ε => ?_
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval, curve_eval]
      congr 3
      rw [smul_smul, smul_smul, mul_comm]) ζ₀ hζim (by
      filter_upwards [self_mem_nhdsWithin] with ε hε ζ hζ
      have hε' : (0 : ℝ) < ε := hε
      have hζ' : 0 < ζ.im := by
        rw [Metric.mem_ball, dist_eq_norm] at hζ
        have := (Complex.abs_im_le_norm (ζ - ζ₀)).trans_lt hζ
        rw [Complex.sub_im, abs_lt] at this; linarith [this.1]
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval]
      refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hε'.ne'))) (hz _ ?_)
      refine tube_of_closed (closedIm_add_real hv x ε) ?_
      rw [smul_smul]
      refine E0_mem ?_
      have : ζ * (ε : ℂ) ^ 2 = ((ε ^ 2 : ℝ) : ℂ) * ζ := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]; positivity) (by
      simp only [hζ₀]; field_simp; ring)
  have h1 := key 0
  have h2 := key 1
  simp only [zero_mul, zero_add, one_mul] at h1 h2
  rw [h1, add_zero] at h2
  exact hC h2

/-- First-order condition at the vertex. -/
theorem first_order_vertex (g : MvPolynomial (Option (Fin m)) ℂ)
    (hz : ∀ v ∈ Tube m, eval v g ≠ 0) (h0 : eval 0 g = 0)
    (h1 : ∃ i, eval 0 (pderiv i g) ≠ 0) (w : Option (Fin m) → ℂ) (hw : w ∈ Tube m) :
    D1 g 0 w ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := h1
  intro hcon
  have hcont : Continuous fun ζ : ℂ => w + ζ • (Pi.single i 1 : Option (Fin m) → ℂ) := by fun_prop
  have hopen := (isOpen_tube (m := m)).preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hw)
  let f : ℝ → Polynomial ℂ := fun ε =>
    Polynomial.C (((ε : ℂ) ^ 1)⁻¹) * line g ((ε : ℂ) • w) ((ε : ℂ) • Pi.single i 1)
  have key := limit_zero (l := 𝓝[>] (0 : ℝ)) f g.totalDegree
    (fun ε => (Polynomial.natDegree_C_mul_le _ _).trans (line_natDegree _ _ _))
    (fun ζ => D1 g 0 w + ζ * eval 0 (pderiv i g)) (fun ζ => by
      have h := tendsto_scaled (curve g 0 (w + ζ • Pi.single i 1) 0) 1 (by
        intro j hj
        interval_cases j
        rw [curve_coeff_zero, h0])
      rw [curve_coeff_one, D1_add, D1_smul, D1_single] at h
      refine h.congr fun ε => ?_
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval, curve_eval]
      congr 3
      rw [zero_add, smul_zero, add_zero, smul_add, smul_smul, smul_smul, mul_comm]) 0 hδ (by
      filter_upwards [self_mem_nhdsWithin] with ε hε ζ hζ
      have hε' : (0 : ℝ) < ε := hε
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, line_eval]
      refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hε'.ne'))) (hz _ ?_)
      have := smul_mem_tube (hball hζ) hε'
      rwa [smul_add, smul_comm (ε : ℂ) ζ] at this)
      (by simpa using hcon)
  have h2 := key 1
  simp only [hcon, one_mul, zero_add] at h2
  exact hi h2

end LeeYang
