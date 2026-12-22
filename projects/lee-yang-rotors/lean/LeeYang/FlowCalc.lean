import LeeYang.Jet

/-! Calculus for linear flows on a finite-dimensional space of polynomials. -/

open MvPolynomial Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LeeYang

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Coefficient spaces. -/
abbrev Co (n : ℕ) := Fin n → ℂ

/-- Derivative of a polynomial along a differentiable curve. -/
theorem hasDerivAt_eval (g : MvPolynomial ι ℂ) (x : ℝ → ι → ℂ) (x' : ι → ℂ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) t) :
    HasDerivAt (fun s => eval (x s) g) (D1 g (x t) x') t := by
  classical
  have hadd : ∀ (p q : MvPolynomial ι ℂ), D1 (p + q) (x t) x' = D1 p (x t) x' + D1 q (x t) x' := by
    intro p q; simp only [D1, map_add, mul_add, sum_add_distrib]
  have hmul : ∀ (p : MvPolynomial ι ℂ) (k : ι),
      D1 (p * X k) (x t) x' = D1 p (x t) x' * x t k + eval (x t) p * x' k := by
    intro p k
    have h1 : ∀ i, x' i * eval (x t) (pderiv i (p * X k)) =
        x' i * eval (x t) (pderiv i p) * x t k + if i = k then eval (x t) p * x' k else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
      by_cases h : i = k
      · subst h; rw [Pi.single_eq_same, map_one, if_pos rfl]; ring
      · rw [Pi.single_apply, if_neg (Ne.symm h), if_neg h, map_zero]; ring
    rw [D1, sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← sum_mul, D1]
    simp
  induction g using MvPolynomial.induction_on with
  | C a => simpa [D1] using hasDerivAt_const t a
  | add p q hp hq =>
    rw [hadd]
    refine (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact map_add (eval (x s)) p q
  | mul_X p k hp =>
    rw [hmul]
    refine (hp.mul (hx k)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show eval (x s) (p * X k) = eval (x s) p * x s k
    rw [map_mul, eval_X]

theorem contDiff_exp_smul (A : Co n →L[ℂ] Co n) (k : WithTop ℕ∞) :
    ContDiff ℝ k fun t : ℝ => NormedSpace.exp (t • A) := by
  have h1 : ContDiff ℝ k (NormedSpace.exp : (Co n →L[ℂ] Co n) → _) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h1.comp (contDiff_id.smul contDiff_const)

theorem hasDerivAt_exp_apply (A : Co n →L[ℂ] Co n) (w : Co n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) w) (A (NormedSpace.exp (t • A) w)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  have := (ContinuousLinearMap.apply ℂ (Co n) w).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt t h
  exact this

theorem exp_add_comm {X Y : Co n →L[ℂ] Co n} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  letI : NormedAlgebra ℚ (Co n →L[ℂ] Co n) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add_of_commute h

/-- Second-order expansion of `e^{τX} e^{τY}`. -/
theorem taylor_exp (X Y : Co n →L[ℂ] Co n) : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    ‖NormedSpace.exp (τ • X) * NormedSpace.exp (τ • Y) - (1 + τ • (X + Y))‖ ≤ K * τ ^ 2 := by
  set f : ℝ → (Co n →L[ℂ] Co n) := fun τ => NormedSpace.exp (τ • X) * NormedSpace.exp (τ • Y)
  have hf : ContDiff ℝ 2 f := (contDiff_exp_smul X 2).mul (contDiff_exp_smul Y 2)
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) (zero_le_one' ℝ)
    (by exact_mod_cast hf.contDiffOn (s := Set.Icc (0 : ℝ) 1))
  have hd : HasDerivAt f (X + Y) 0 := by
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X 0).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y 0)
    have e : X * NormedSpace.exp ((0 : ℝ) • X) * NormedSpace.exp ((0 : ℝ) • Y) +
        NormedSpace.exp ((0 : ℝ) • X) * (Y * NormedSpace.exp ((0 : ℝ) • Y)) = X + Y := by
      simp [NormedSpace.exp_zero]
    rw [e] at this
    exact this
  refine ⟨max C 0, le_max_right _ _, fun τ hτ => ?_⟩
  have h := hC τ hτ
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one 0 (by simp))] at h
  have h0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
  rw [h0] at h
  have h1 : ‖f τ - (1 + τ • (X + Y))‖ ≤ C * τ ^ 2 := by simpa using h
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- A linear map into polynomials, expanded in the standard basis. -/
theorem phi_expand (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) (w : Co n) :
    Φ w = ∑ b, w b • Φ (Pi.single b 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← map_smul]; congr 1
  rw [← Pi.single_smul]; simp

theorem eval_phi (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) (w : Co n) (q : ι → ℂ) :
    eval q (Φ w) = ∑ b, w b * eval q (Φ (Pi.single b 1)) := by
  rw [phi_expand, map_sum]; simp [smul_eval]

theorem eval_pderiv_phi (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) (w : Co n) (q : ι → ℂ) (i : ι) :
    eval q (pderiv i (Φ w)) = ∑ b, w b * eval q (pderiv i (Φ (Pi.single b 1))) := by
  rw [phi_expand, map_sum, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul, smul_eval]

theorem continuous_eval_phi (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) :
    Continuous fun p : Co n × (ι → ℂ) => eval p.2 (Φ p.1) := by
  rw [show (fun p : Co n × (ι → ℂ) => eval p.2 (Φ p.1)) = fun p =>
    ∑ b, p.1 b * eval p.2 (Φ (Pi.single b 1)) from funext fun p => eval_phi Φ _ _]
  refine continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_apply b).comp continuous_fst).mul
    ((MvPolynomial.continuous_eval _).comp continuous_snd)

theorem continuous_eval_pderiv_phi (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) (i : ι) :
    Continuous fun p : Co n × (ι → ℂ) => eval p.2 (pderiv i (Φ p.1)) := by
  rw [show (fun p : Co n × (ι → ℂ) => eval p.2 (pderiv i (Φ p.1))) = fun p =>
    ∑ b, p.1 b * eval p.2 (pderiv i (Φ (Pi.single b 1))) from
    funext fun p => eval_pderiv_phi Φ _ _ _]
  refine continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_apply b).comp continuous_fst).mul
    ((MvPolynomial.continuous_eval _).comp continuous_snd)

/-- The dilation flow acts on the argument. -/
theorem dilation (Φ : Co n →ₗ[ℂ] MvPolynomial ι ℂ) (B : Co n →L[ℂ] Co n)
    (hB : ∀ w q, eval q (Φ (B w)) = -D1 (Φ w) q q) (s : ℝ) (w : Co n) (q : ι → ℂ) :
    eval q (Φ (NormedSpace.exp (s • B) w)) = eval ((Real.exp (-s) : ℂ) • q) (Φ w) := by
  -- differentiate `s ↦ (e^{sB} w)(e^{s-s₀} q)`
  set x : ℝ → ι → ℂ := fun t i => ((Real.exp (t - s) : ℝ) : ℂ) * q i with hx
  set W : ℝ → Co n := fun t => NormedSpace.exp (t • B) w with hW
  have hWd : ∀ t, HasDerivAt W (B (W t)) t := fun t => hasDerivAt_exp_apply B w t
  have hxd : ∀ t i, HasDerivAt (fun t => x t i) (x t i) t := by
    intro t i
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t - s)) (Real.exp (t - s)) t := by
      simpa using ((hasDerivAt_id t).sub_const s).exp
    exact h1.ofReal_comp.mul_const (q i)
  have hd : ∀ t, HasDerivAt (fun t => eval (x t) (Φ (W t))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => ∑ b, W t b * eval (x t) (Φ (Pi.single b 1)))
        (∑ b, (B (W t) b * eval (x t) (Φ (Pi.single b 1)) +
          W t b * D1 (Φ (Pi.single b 1)) (x t) (x t))) t := by
      refine HasDerivAt.fun_sum fun b _ => ?_
      exact ((hasDerivAt_pi.1 (hWd t)) b).mul (hasDerivAt_eval _ x (x t) t (hxd t))
    have h2 : ∑ b, (B (W t) b * eval (x t) (Φ (Pi.single b 1)) +
          W t b * D1 (Φ (Pi.single b 1)) (x t) (x t)) = 0 := by
      rw [sum_add_distrib, ← eval_phi, hB]
      have : D1 (Φ (W t)) (x t) (x t) = ∑ b, W t b * D1 (Φ (Pi.single b 1)) (x t) (x t) := by
        simp only [D1, eval_pderiv_phi Φ (W t), mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
      rw [this]; ring
    rw [h2] at h1
    rw [show (fun t => eval (x t) (Φ (W t))) = fun t => ∑ b, W t b * eval (x t) (Φ (Pi.single b 1))
      from funext fun t => eval_phi Φ _ _]
    exact h1
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  have e1 : x s = q := by funext i; simp [hx]
  have e2 : x 0 = (Real.exp (-s) : ℂ) • q := by funext i; simp [hx]
  have e3 : W 0 = w := by simp [hW, NormedSpace.exp_zero]
  simp only [e1, e2, e3] at hconst
  exact hconst

end LeeYang
