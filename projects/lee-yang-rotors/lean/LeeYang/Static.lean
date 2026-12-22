import LeeYang.FrameExists

/-! The static boundary lemma: at a simple boundary zero there is a family in the closed Lie ball
along which `p - τ Δp = O(τ²)`.  All three kinds of boundary points are covered. -/

open MvPolynomial Finset Filter Topology

namespace LeeYang

variable {m : ℕ}

/-- The coordinates of `Xq` as polynomials. -/
noncomputable def XqP (m : ℕ) : Option (Fin (m + 2)) → MvPolynomial (Fin (m + 1)) ℂ :=
  fun o => o.elim (1 + ∑ i, X i ^ 2) (Fin.cons (1 - ∑ i, X i ^ 2) fun i => C 2 * X i)

/-- The function `p(q) = P(X₀(q), X(q))` as a polynomial in `q`. -/
noncomputable def pull (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ := aeval (XqP m) P

theorem eval_XqP (q : Fin (m + 1) → ℂ) : (fun o => eval q (XqP m o)) = Xq q := by
  funext o
  cases o with
  | none => simp [XqP, Xq]
  | some p => refine Fin.cases ?_ (fun i => ?_) p <;> simp [XqP, Xq]

theorem eval_pull (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (q : Fin (m + 1) → ℂ) :
    eval q (pull P) = eval (Xq q) P := by
  rw [pull, eval_aeval_mv, eval_XqP]

/-- The tangent vectors `∂ᵢ X`. -/
noncomputable def tang (q : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : Option (Fin (m + 2)) → ℂ :=
  fun o => eval q (pderiv i (XqP m o))

theorem eval_pderiv_pull (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (q : Fin (m + 1) → ℂ)
    (i : Fin (m + 1)) : eval q (pderiv i (pull P)) = D1 P (Xq q) (tang q i) := by
  rw [pull, first_chain, eval_XqP]; rfl

theorem pderiv_sumsq (i : Fin (m + 1)) :
    pderiv i (∑ j, X j ^ 2 : MvPolynomial (Fin (m + 1)) ℂ) = C 2 * X i := by
  rw [map_sum, sum_eq_single i (fun k _ hk => by
    rw [pderiv_pow, pderiv_X_of_ne hk]; simp) (by simp), pderiv_pow, pderiv_X_self]
  simp [show (C (2 : ℂ) : MvPolynomial (Fin (m + 1)) ℂ) = 2 by simp [map_ofNat]]

theorem tang_none (q : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : tang q i none = 2 * q i := by
  simp only [tang, XqP, Option.elim]
  rw [map_add, pderiv_sumsq, pderiv_one]; simp

theorem tang_zero (q : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    tang q i (some 0) = -(2 * q i) := by
  simp only [tang, XqP, Option.elim, Fin.cons_zero]
  rw [map_sub, pderiv_sumsq, pderiv_one]; simp

theorem tang_succ (q : Fin (m + 1) → ℂ) (i j : Fin (m + 1)) :
    tang q i (some j.succ) = if j = i then 2 else 0 := by
  classical
  simp only [tang, XqP, Option.elim, Fin.cons_succ]
  rw [pderiv_C_mul, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem tang_tangent (q : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    tang q i none * Xq q none = ∑ j, Xq q (some j) * tang q i (some j) := by
  rw [Fin.sum_univ_succ, tang_none, tang_zero, Xq_none, Xq_zero]
  simp only [Xq_succ, tang_succ, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

theorem Xq_cone (q : Fin (m + 1) → ℂ) :
    Xq q (some 0) ^ 2 + ∑ i : Fin (m + 1), Xq q (some i.succ) ^ 2 = Xq q none ^ 2 := by
  simp only [Xq_none, Xq_zero, Xq_succ, mul_pow, ← mul_sum]; ring

theorem D1_smul_point {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} {N : ℕ}
    (hP : P.IsHomogeneous N) (c : ℂ) (x u : σ → ℂ) :
    D1 P (c • x) u = c ^ (N - 1) * D1 P x u := by
  rw [D1, D1, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_smul_homog (hP.pderiv (i := i))]; ring

/-- Case `X₀ = 0`. -/
theorem lap_at_infinity {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ}
    (hP : P.IsHomogeneous N) (x : Option (Fin (m + 2)) → ℂ) (hx : x none = 0)
    (h0 : eval x P = 0) : eval x (lap P) = 0 := by
  have hs : spat x = x := by funext o; cases o <;> simp [spat, hx]
  have h1 : D1 P x x = 0 := by rw [euler_one hP, h0, mul_zero]
  rw [eval_lap, hs, hx, euler_two hP, h1]; ring

theorem isBigO_two (p : Polynomial ℂ) (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) :
    ∃ K : ℝ, ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖p.eval (τ : ℂ)‖ ≤ K * τ ^ 2 := by
  have h := (tendsto_scaled p 2 (by intro j hj; interval_cases j <;> assumption)).norm
  refine ⟨‖p.coeff 2‖ + 1, ?_⟩
  filter_upwards [h.eventually_lt_const (lt_add_one _), self_mem_nhdsWithin] with τ hτ hpos
  have hpos' : (0 : ℝ) < τ := hpos
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_mul_lt_iff₀ (by positivity)] at hτ
  linarith

theorem static {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (hz : ∀ q : Fin (m + 1) → ℂ, Ball q → eval q (pull P) ≠ 0) (q : Fin (m + 1) → ℂ)
    (hcl : CBall q) (hnb : ¬ Ball q) (h0 : eval q (pull P) = 0)
    (h1 : ∃ i, eval q (pderiv i (pull P)) ≠ 0) :
    ∃ (γ : ℝ → Fin (m + 1) → ℂ) (K : ℝ), (∀ᶠ τ in 𝓝[>] 0, CBall (γ τ) ∧
      ‖eval (γ τ) (pull P) - τ * eval (γ τ) (pull (lap P))‖ ≤ K * τ ^ 2) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 q) := by
  rw [eval_pull] at h0
  by_cases hX : Xq q none = 0
  · refine ⟨fun _ => q, 0, Eventually.of_forall fun τ => ⟨hcl, ?_⟩, tendsto_const_nhds⟩
    rw [eval_pull, eval_pull, h0, lap_at_infinity hP _ hX h0]; simp
  -- the point `s` of the complex sphere
  set x0 := Xq q none with hx0
  set s : Option (Fin (m + 2)) → ℂ := x0⁻¹ • Xq q with hs
  have hs1 : s none = 1 := by simp [hs, ← hx0, hX]
  have hsc : s (some 0) ^ 2 + ∑ i : Fin (m + 1), s (some i.succ) ^ 2 = 1 := by
    simp only [hs, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [← mul_add, Xq_cone, ← hx0]; field_simp
  have hnx : 0 < ‖x0‖ ^ 2 := by positivity
  have hre : (s (some 0)).re = (1 - ‖∑ i, q i ^ 2‖ ^ 2) / ‖x0‖ ^ 2 := by
    have : s (some 0) = Xq q (some 0) / x0 := by simp [hs, div_eq_inv_mul]
    rw [this, Complex.div_re, ← Complex.normSq_eq_norm_sq x0, Xq_zero, ← add_div]
    congr 1
    rw [hx0, Xq_none, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have hnorms : ∑ i : Fin (m + 1), ‖s (some i.succ)‖ ^ 2 - (1 + ‖s (some 0)‖ ^ 2) =
      2 * (2 * ∑ i, ‖q i‖ ^ 2 - (1 + ‖∑ i, q i ^ 2‖ ^ 2)) / ‖x0‖ ^ 2 := by
    have e1 : ∀ i : Fin (m + 1), ‖s (some i.succ)‖ ^ 2 = 4 * ‖q i‖ ^ 2 / ‖x0‖ ^ 2 := by
      intro i
      simp only [hs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Xq_succ, mul_pow, inv_pow]
      norm_num; ring
    have e2 : ‖s (some 0)‖ ^ 2 = ‖Xq q (some 0)‖ ^ 2 / ‖x0‖ ^ 2 := by
      simp only [hs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, mul_pow, inv_pow]; ring
    have e3 : ‖Xq q (some 0)‖ ^ 2 + ‖x0‖ ^ 2 = 2 + 2 * ‖∑ i, q i ^ 2‖ ^ 2 := by
      rw [hx0, Xq_zero, Xq_none]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    simp only [e1]
    rw [e2, ← sum_div, ← mul_sum]
    field_simp
    linarith
  have hreals : ∑ i : Fin (m + 1), ‖s (some i.succ)‖ ^ 2 - (1 + ‖s (some 0)‖ ^ 2) =
      2 * (∑ i : Fin (m + 1), (s (some i.succ)).im ^ 2 - (s (some 0)).re ^ 2) := by
    have h2 := congrArg Complex.re hsc
    rw [Complex.add_re, Complex.re_sum] at h2
    simp only [sq, Complex.mul_re, sum_sub_distrib, Complex.one_re] at h2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sum_add_distrib]
    simp only [sq]; linarith
  have hl : 0 ≤ (s (some 0)).re := by
    rw [hre]
    have : ‖∑ i, q i ^ 2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hcl.1
    exact div_nonneg (by linarith) hnx.le
  have hw : ∑ i : Fin (m + 1), (s (some i.succ)).im ^ 2 = (s (some 0)).re ^ 2 := by
    have hle : ∑ i : Fin (m + 1), (s (some i.succ)).im ^ 2 ≤ (s (some 0)).re ^ 2 := by
      have : 2 * (2 * ∑ i, ‖q i‖ ^ 2 - (1 + ‖∑ i, q i ^ 2‖ ^ 2)) / ‖x0‖ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hcl.2]) hnx.le
      linarith
    rcases hl.eq_or_lt with h | h
    · rw [← h] at hle ⊢
      exact le_antisymm hle (by simpa using sum_nonneg fun _ _ => sq_nonneg _)
    · refine le_antisymm hle (le_of_not_gt fun hlt => hnb ⟨?_, ?_⟩)
      · rw [hre] at h
        have := (div_pos_iff_of_pos_right hnx).1 h
        exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by linarith)
      · have h3 : 2 * (2 * ∑ i, ‖q i‖ ^ 2 - (1 + ‖∑ i, q i ^ 2‖ ^ 2)) / ‖x0‖ ^ 2 < 0 := by
          linarith
        have := (div_neg_iff.1 h3).resolve_left (by rintro ⟨_, h4⟩; linarith)
        linarith [this.1]
  obtain ⟨F, c, n, hc, hn, hchart⟩ := exists_chart s hs1 hsc hl hw
  set v : Option (Fin m) → ℂ := ((c : ℂ) * Complex.I) • nu n with hv
  set g := F.pullF P with hg
  have hzg : ∀ v ∈ Tube m, eval v g ≠ 0 :=
    F.zero_free hP fun q hq => by rw [← eval_pull]; exact hz q hq
  have hsP : eval s P = 0 := by rw [hs, eval_smul_homog hP, h0, mul_zero]
  have hg0 : eval v g = 0 := by rw [hg, F.eval_pullF, hchart, hsP]
  have hnull : -(v none) ^ 2 + ∑ j, v (some j) ^ 2 = 0 := by
    rcases hc.eq_or_lt with h | h
    · rw [hv, ← h]; simp
    · have h1 : ((∑ j, n j ^ 2 : ℝ) : ℂ) = 1 := by rw [hn h]; simp
      push_cast at h1
      simp only [hv, nu, Pi.smul_apply, Option.elim, smul_eq_mul, mul_pow, ← mul_sum, h1]; ring
  have hg1 : ∃ a, eval v (pderiv a g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := h1
    apply hi
    have h2 := F.grad_zero hP v hnull (by rw [hchart, hsP]) hcon (tang q i) (by
      rw [hchart]
      have h3 := tang_tangent q i
      rw [← hx0] at h3
      simp only [hs, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      rw [← h3]; field_simp)
    rw [hchart, hs, D1_smul_point hP] at h2
    rw [eval_pderiv_pull]
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (inv_ne_zero hX))
  have hvcl : ClosedIm v := by
    rcases hc.eq_or_lt with h | h
    · rw [hv, ← h]; simp [ClosedIm]
    · exact closed_nu n (hn h) (by simpa using hc)
  obtain ⟨hC, hrad, him⟩ : eval v (pderiv none g) ≠ 0 ∧ D1 g v v = 0 ∧
      0 ≤ (eval v (box g) / eval v (pderiv none g)).im := by
    rcases hc.eq_or_lt with h | h
    · have hv0 : v = 0 := by rw [hv, ← h]; simp
      rw [hv0] at hg0 hg1 ⊢
      obtain ⟨h2, h3⟩ := flat_vertex g hzg hg0 hg1
      exact ⟨h2, by simp [D1], h3⟩
    · exact flat_null g hzg n (hn h) c h hg0 hg1
  set Cc := eval v (pderiv none g) with hCc
  have hbox : eval v (box g) = eval s (lap P) := by
    rw [hg, F.box_eq hP v hnull (by rw [hchart, hsP]) (by rw [← F.radial P v hnull]; exact hrad),
      hchart]
  set ω := eval v (box g) / Cc with hω
  let vt : ℝ → Option (Fin m) → ℂ := fun τ => v + (τ : ℂ) • ω • E0 m
  let xt : ℝ → Option (Fin (m + 2)) → ℂ := fun τ => F.chart (vt τ)
  let γ : ℝ → Fin (m + 1) → ℂ := fun τ i => xt τ (some i.succ) / (xt τ none + xt τ (some 0))
  have hvt : Continuous vt := by fun_prop
  have hxt : Continuous xt := F.continuous_chart.comp hvt
  have hxo : ∀ o, Continuous fun τ => xt τ o := fun o => continuous_pi_iff.1 hxt o
  have hxt0 : xt 0 = s := by simp [xt, vt, hchart]
  have hden0 : xt 0 none + xt 0 (some 0) ≠ 0 := by
    rw [hxt0, hs1]; intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hdenc : Continuous fun τ => xt τ none + xt τ (some 0) :=
    (hxo _).add (hxo _)
  have hden : ∀ᶠ τ in 𝓝[>] (0 : ℝ), xt τ none + xt τ (some 0) ≠ 0 :=
    (hdenc.continuousAt.eventually_ne hden0).filter_mono nhdsWithin_le_nhds
  have hγ0 : γ 0 = q := by
    funext i
    have e1 : xt 0 none + xt 0 (some 0) = x0⁻¹ * 2 := by
      rw [hxt0, hs]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Xq_none, Xq_zero]; ring
    simp only [γ, e1]
    rw [hxt0, hs, Pi.smul_apply, smul_eq_mul, Xq_succ]
    field_simp
  have hγc : ContinuousAt γ 0 := by
    refine continuousAt_pi.2 fun i => ?_
    exact ((hxo _).continuousAt).div hdenc.continuousAt hden0
  -- the polynomial in `τ`
  let h : Polynomial ℂ := curve g v (ω • E0 m) 0 - Polynomial.X * curve (F.pullF (lap P)) v (ω • E0 m) 0
  have hh0 : h.coeff 0 = 0 := by
    simp only [h, Polynomial.coeff_sub, curve_coeff_zero, Polynomial.coeff_X_mul_zero, hg0, sub_zero]
  have hh1 : h.coeff 1 = 0 := by
    simp only [h, Polynomial.coeff_sub, curve_coeff_one, D1_smul, D1_E0]
    rw [show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul, curve_coeff_zero, F.eval_pullF,
      hchart, ← hbox, ← hCc, hω, div_mul_cancel₀ _ hC, sub_self]
  obtain ⟨K, hK⟩ := isBigO_two h hh0 hh1
  have hheval : ∀ τ : ℝ, h.eval (τ : ℂ) = eval (xt τ) P - τ * eval (xt τ) (lap P) := by
    intro τ
    simp only [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, curve_eval,
      smul_zero, add_zero, hg, F.eval_pullF, xt, vt]
  -- the scaling factor
  let fac : ℝ → ℝ := fun τ => ‖(((xt τ none + xt τ (some 0)) / 2) ^ N)⁻¹‖
  have hfac : ContinuousAt fac 0 := by
    refine ContinuousAt.norm (ContinuousAt.inv₀ ?_ ?_)
    · exact ((hdenc.div_const 2).pow N).continuousAt
    · exact pow_ne_zero _ (div_ne_zero hden0 two_ne_zero)
  have hfacb : ∀ᶠ τ in 𝓝[>] (0 : ℝ), fac τ < fac 0 + 1 :=
    (hfac.eventually (gt_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds
  refine ⟨γ, (fac 0 + 1) * K, ?_, ?_⟩
  · filter_upwards [hden, hK, hfacb, self_mem_nhdsWithin] with τ hd hKτ hfτ hpos
    have hpos' : (0 : ℝ) < τ := hpos
    have hcone := F.chart_cone (vt τ)
    have hclosed : ClosedIm (vt τ) := by
      have hi : 0 ≤ τ * ω.im := mul_nonneg hpos'.le him
      have e0 : (vt τ none).im = (v none).im + τ * ω.im := by
        simp [vt]
      have ej : ∀ j, (vt τ (some j)).im = (v (some j)).im := by intro j; simp [vt]
      refine ⟨by rw [e0]; linarith [hvcl.1], ?_⟩
      simp only [ej]; rw [e0]
      have := hvcl.2; have := hvcl.1
      nlinarith
    refine ⟨cball_of_cone (xt τ) hcone hd (F.chart_re_closed _ hclosed) ?_, ?_⟩
    · have := F.chart_norm (vt τ)
      have h2 := hclosed.2
      show ∑ i : Fin (m + 1), ‖F.chart (vt τ) (some i.succ)‖ ^ 2 ≤ _
      linarith
    · have hlift := lift_cone (xt τ) hcone hd
      have hP1 : eval (xt τ) P = ((xt τ none + xt τ (some 0)) / 2) ^ N * eval (γ τ) (pull P) := by
        rw [eval_pull]; nth_rewrite 1 [hlift]; rw [eval_smul_homog hP]
      have hP2 : eval (xt τ) (lap P) =
          ((xt τ none + xt τ (some 0)) / 2) ^ N * eval (γ τ) (pull (lap P)) := by
        rw [eval_pull]; nth_rewrite 1 [hlift]; rw [eval_smul_homog (lap_homog hP)]
      have hne : ((xt τ none + xt τ (some 0)) / 2) ^ N ≠ 0 :=
        pow_ne_zero _ (div_ne_zero hd two_ne_zero)
      have : eval (γ τ) (pull P) - τ * eval (γ τ) (pull (lap P)) =
          (((xt τ none + xt τ (some 0)) / 2) ^ N)⁻¹ * h.eval (τ : ℂ) := by
        rw [hheval, hP1, hP2]; field_simp
      rw [this, norm_mul, mul_assoc]
      refine mul_le_mul hfτ.le hKτ (norm_nonneg _) ?_
      have : 0 ≤ fac 0 := norm_nonneg _
      linarith
  · have := hγc.tendsto
    rw [hγ0] at this
    exact this.mono_left nhdsWithin_le_nhds

end LeeYang
