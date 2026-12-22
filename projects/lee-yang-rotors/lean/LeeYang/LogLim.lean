import LeeYang.ImagZeros

/-! Limits of even polynomials with imaginary zeros: logarithmic derivative and moments. -/

open Finset Filter Topology

namespace LeeYang

theorem LP_cons (c : ℂ) (a : ℝ) (A : Multiset ℝ) (z : ℂ) :
    LP c (a ::ₘ A) z = (1 + (a : ℂ) * z ^ 2) * LP c A z := by
  simp only [LP, Multiset.map_cons, Multiset.prod_cons]; ring

theorem LP_diff (c : ℂ) (A : Multiset ℝ) : Differentiable ℂ (LP c A) := by
  induction A using Multiset.induction_on with
  | empty => unfold LP; simp
  | cons a A ih =>
    have : LP c (a ::ₘ A) = fun z => (1 + (a : ℂ) * z ^ 2) * LP c A z := funext (LP_cons c a A)
    rw [this]; exact (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + (a : ℂ) * z ^ 2).mul ih

theorem LP_ne {c : ℂ} (hc : c ≠ 0) {A : Multiset ℝ} {z : ℂ} (h : ∀ a ∈ A, 1 + (a : ℂ) * z ^ 2 ≠ 0) :
    LP c A z ≠ 0 := by
  refine mul_ne_zero hc (Multiset.prod_ne_zero fun h0 => ?_)
  obtain ⟨a, ha, h1⟩ := Multiset.mem_map.1 h0
  exact h a ha h1

theorem logDeriv_LP {c : ℂ} (hc : c ≠ 0) {A : Multiset ℝ} {z : ℂ}
    (h : ∀ a ∈ A, 1 + (a : ℂ) * z ^ 2 ≠ 0) :
    logDeriv (LP c A) z = (A.map fun a : ℝ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)).sum := by
  induction A using Multiset.induction_on with
  | empty =>
    have : LP c 0 = fun _ => c := by funext z; simp [LP]
    rw [this]; simp [logDeriv_apply]
  | cons a A ih =>
    have h1 : LP c (a ::ₘ A) = fun z => (1 + (a : ℂ) * z ^ 2) * LP c A z := funext (LP_cons c a A)
    have ha := h a (Multiset.mem_cons_self a A)
    have hA : ∀ b ∈ A, 1 + (b : ℂ) * z ^ 2 ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [h1, logDeriv_mul z ha (LP_ne hc hA) (by fun_prop) (LP_diff c A z), ih hA,
      Multiset.map_cons, Multiset.sum_cons]
    congr 1
    rw [logDeriv_apply]
    congr 1
    have h2 : HasDerivAt (fun z : ℂ => 1 + (a : ℂ) * z ^ 2) ((a : ℂ) * (2 * z)) z := by
      have := ((hasDerivAt_pow 2 z).const_mul (a : ℂ)).const_add 1
      simpa using this
    rw [h2.deriv]; ring

/-- A sequence of even polynomials with imaginary zeros that converges to `f`. -/
structure LYLimit (p : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  form : ∀ᶠ M in atTop, ∃ A : Multiset ℝ, (∀ a ∈ A, 0 ≤ a) ∧ p M 0 ≠ 0 ∧ ∀ z, p M z = LP (p M 0) A z
  lim : TendstoLocallyUniformlyOn p f atTop Set.univ
  ne : f 0 ≠ 0

variable {p : ℕ → ℂ → ℂ} {f : ℂ → ℂ}

theorem LYLimit.form' (h : LYLimit p f) : ∀ᶠ M in atTop, ∃ c : ℂ, c ≠ 0 ∧ ∃ A : Multiset ℝ,
    (∀ a ∈ A, 0 ≤ a) ∧ p M = LP c A := by
  filter_upwards [h.form] with M hM
  obtain ⟨A, h1, h2, h3⟩ := hM
  exact ⟨_, h2, A, h1, funext h3⟩

theorem LYLimit.diff_ev (h : LYLimit p f) : ∀ᶠ M in atTop, DifferentiableOn ℂ (p M) Set.univ := by
  filter_upwards [h.form'] with M hM
  obtain ⟨c, _, A, _, h3⟩ := hM
  rw [h3]; exact (LP_diff c A).differentiableOn

theorem LYLimit.diff (h : LYLimit p f) : Differentiable ℂ f := fun z =>
  (h.lim.differentiableOn h.diff_ev isOpen_univ z trivial).differentiableAt univ_mem

/-- `f'(h)/(h f(h))` is real and non-increasing on the positive axis. -/
theorem LYLimit.mono (h : LYLimit p f) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hfx : f x ≠ 0)
    (hfy : f y ≠ 0) : (logDeriv f y / y).re ≤ (logDeriv f x / x).re := by
  have key : ∀ t : ℝ, f t ≠ 0 → Tendsto (fun M => (logDeriv (p M) t / t).re) atTop
      (𝓝 (logDeriv f t / t).re) := fun t ht =>
    (Complex.continuous_re.tendsto _).comp
      ((Complex.logDeriv_tendsto isOpen_univ (Set.mem_univ (t : ℂ)) h.lim h.diff_ev ht).div_const _)
  refine le_of_tendsto_of_tendsto (key y hfy) (key x hfx) ?_
  filter_upwards [h.form'] with M hM
  obtain ⟨c, hc, A, hA, hpM⟩ := hM
  have hval : ∀ t : ℝ, 0 < t → (logDeriv (p M) t / t).re =
      (A.map fun a : ℝ => 2 * a / (1 + a * t ^ 2)).sum := by
    intro t ht
    have h1 : ∀ a ∈ A, 1 + (a : ℂ) * (t : ℂ) ^ 2 ≠ 0 := by
      intro a ha
      have : 0 < 1 + a * t ^ 2 := by have := hA a ha; positivity
      exact_mod_cast this.ne'
    have h2 : logDeriv (p M) t / t = (((A.map fun a : ℝ => 2 * a / (1 + a * t ^ 2)).sum : ℝ) : ℂ) := by
      rw [hpM, logDeriv_LP hc h1, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
      have h3 := map_multiset_sum Complex.ofRealHom (A.map fun a : ℝ => 2 * a / (1 + a * t ^ 2))
      refine Eq.trans ?_ h3.symm
      rw [Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
      have h4 := h1 a ha
      have h5 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      show 2 * (a : ℂ) * t / (1 + a * t ^ 2) * (t : ℂ)⁻¹ = ((2 * a / (1 + a * t ^ 2) : ℝ) : ℂ)
      push_cast; field_simp
    rw [h2, Complex.ofReal_re]
  rw [hval y (hx.trans_le hxy), hval x hx]
  refine Multiset.sum_map_le_sum_map _ _ fun a ha => ?_
  have h0 := hA a ha
  have h1 : 0 < 1 + a * x ^ 2 := by positivity
  refine div_le_div_of_nonneg_left (by positivity) h1 ?_
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 2) h0
  linarith

/-- Iterated derivatives converge. -/
theorem LYLimit.iter (h : LYLimit p f) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun M => iteratedDeriv k (p M)) (iteratedDeriv k f) atTop Set.univ ∧
      ∀ᶠ M in atTop, DifferentiableOn ℂ (iteratedDeriv k (p M)) Set.univ := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; exact ⟨h.lim, h.diff_ev⟩
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    refine ⟨ih.1.deriv ih.2 isOpen_univ, ?_⟩
    filter_upwards [ih.2] with M hM
    exact hM.deriv isOpen_univ

theorem LYLimit.iter_zero (h : LYLimit p f) (k : ℕ) :
    Tendsto (fun M => iteratedDeriv k (p M) 0) atTop (𝓝 (iteratedDeriv k f 0)) :=
  (h.iter k).1.tendsto_at (Set.mem_univ 0)

theorem analytic_logDeriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 ≠ 0) :
    AnalyticAt ℂ (logDeriv g) 0 := by
  have h1 : AnalyticAt ℂ g 0 := hg.analyticAt 0
  exact h1.deriv.div h1 h0

/-- Leibniz recursion for the derivatives of the logarithmic derivative. -/
theorem logDeriv_rec {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 ≠ 0) (k : ℕ) :
    iteratedDeriv k (logDeriv g) 0 * g 0 = iteratedDeriv (k + 1) g 0 -
      ∑ i ∈ range k, k.choose i * iteratedDeriv i (logDeriv g) 0 * iteratedDeriv (k - i) g 0 := by
  have h1 : deriv g =ᶠ[𝓝 0] logDeriv g * g := by
    filter_upwards [hg.continuous.continuousAt.eventually_ne h0] with z hz
    rw [Pi.mul_apply, logDeriv_apply, div_mul_cancel₀ _ hz]
  have h2 := h1.iteratedDeriv_eq k
  rw [iteratedDeriv_mul (analytic_logDeriv hg h0).contDiffAt (hg.analyticAt 0).contDiffAt,
    sum_range_succ, ← iteratedDeriv_succ'] at h2
  rw [h2]; simp

theorem LYLimit.log_iter (h : LYLimit p f) (k : ℕ) :
    Tendsto (fun M => iteratedDeriv k (logDeriv (p M)) 0) atTop
      (𝓝 (iteratedDeriv k (logDeriv f) 0)) := by
  have hev : ∀ᶠ M in atTop, Differentiable ℂ (p M) ∧ p M 0 ≠ 0 := by
    filter_upwards [h.form', h.form] with M hM hM'
    obtain ⟨c, _, A, _, h3⟩ := hM
    obtain ⟨_, _, h4, _⟩ := hM'
    exact ⟨by rw [h3]; exact LP_diff c A, h4⟩
  have h0 : Tendsto (fun M => p M 0) atTop (𝓝 (f 0)) := h.lim.tendsto_at (Set.mem_univ 0)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 : Tendsto (fun M => (iteratedDeriv (k + 1) (p M) 0 -
        ∑ i ∈ range k, k.choose i * iteratedDeriv i (logDeriv (p M)) 0 *
          iteratedDeriv (k - i) (p M) 0) / p M 0) atTop
        (𝓝 ((iteratedDeriv (k + 1) f 0 - ∑ i ∈ range k, k.choose i *
          iteratedDeriv i (logDeriv f) 0 * iteratedDeriv (k - i) f 0) / f 0)) := by
      refine ((h.iter_zero (k + 1)).sub (tendsto_finsetSum _ fun i hi => ?_)).div h0 h.ne
      exact ((ih i (mem_range.1 hi)).const_mul _).mul (h.iter_zero _)
    rw [← logDeriv_rec h.diff h.ne, mul_div_cancel_right₀ _ h.ne] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with M hM
    rw [← logDeriv_rec hM.1 hM.2, mul_div_cancel_right₀ _ hM.2]

/-- Odd derivatives at zero of `2az/(1+az²)`. -/
theorem term_iter {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    iteratedDeriv (2 * n + 1) (fun z : ℂ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)) 0 =
      (((-1) ^ n * (2 * (2 * n + 1).factorial * a ^ (n + 1)) : ℝ) : ℂ) := by
  rcases ha.eq_or_lt with rfl | hpos
  · have : (fun z : ℂ => 2 * ((0 : ℝ) : ℂ) * z / (1 + ((0 : ℝ) : ℂ) * z ^ 2)) = fun _ => 0 := by
      funext z; simp
    rw [this, iteratedDeriv_const]; simp
  set b := Real.sqrt a with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 hpos
  have hba : (b : ℂ) ^ 2 = a := by rw [← Complex.ofReal_pow, hb, Real.sq_sqrt ha]
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
  set r : ℂ := Complex.I / b with hr
  have hr2 : r ^ 2 * a = -1 := by rw [← hba, hr, div_pow, Complex.I_sq]; field_simp
  have hr0 : r ≠ 0 := by rintro h; rw [h] at hr2; simp at hr2
  clear_value r
  have h1 : (fun z : ℂ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)) =ᶠ[𝓝 0]
      (fun z => (z - r)⁻¹) + fun z => (z + r)⁻¹ := by
    have e1 : ∀ᶠ z : ℂ in 𝓝 0, z - r ≠ 0 :=
      (by fun_prop : ContinuousAt (fun z : ℂ => z - r) 0).eventually_ne (by simpa using hr0)
    have e2 : ∀ᶠ z : ℂ in 𝓝 0, z + r ≠ 0 :=
      (by fun_prop : ContinuousAt (fun z : ℂ => z + r) 0).eventually_ne (by simpa using hr0)
    filter_upwards [e1, e2] with z h2 h3
    have h4 : 1 + (a : ℂ) * z ^ 2 = a * ((z - r) * (z + r)) := by linear_combination hr2
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    rw [Pi.add_apply, h4]; field_simp; ring
  have ci : ∀ s : ℂ, s ≠ 0 → ContDiffAt ℂ (2 * n + 1 : ℕ) (fun z => (z + s)⁻¹) 0 := by
    intro s hs
    exact (contDiffAt_id.add contDiffAt_const).inv (by simpa using hs)
  have di : ∀ s : ℂ, iteratedDeriv (2 * n + 1) (fun z => (z + s)⁻¹) 0 =
      (-1) ^ (2 * n + 1) * (2 * n + 1).factorial * s ^ (-1 - ((2 * n + 1 : ℕ) : ℤ)) := by
    intro s
    have h2 := congrFun (iteratedDeriv_comp_add_const (𝕜 := ℂ) (2 * n + 1) (fun z : ℂ => z⁻¹) s) 0
    rw [h2, zero_add, iteratedDeriv_eq_iterate]
    exact iter_deriv_inv (𝕜 := ℂ) (2 * n + 1) s
  have hs : (fun z : ℂ => (z - r)⁻¹) = fun z => (z + -r)⁻¹ := by funext z; rw [sub_eq_add_neg]
  rw [h1.iteratedDeriv_eq, hs, iteratedDeriv_add (ci _ (neg_ne_zero.2 hr0)) (ci _ hr0), di, di]
  have hpw : ∀ s : ℂ, s ^ 2 = r ^ 2 → s ^ (-1 - ((2 * n + 1 : ℕ) : ℤ)) = (-(a : ℂ)) ^ (n + 1) := by
    intro s hs
    have e1 : (-1 - ((2 * n + 1 : ℕ) : ℤ)) = -((2 * (n + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e1, zpow_neg, zpow_natCast, pow_mul, hs, ← inv_pow]
    congr 1
    have : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
    field_simp; linear_combination hr2
  rw [hpw _ (by ring), hpw _ rfl, Odd.neg_one_pow ⟨n, rfl⟩, neg_pow (a : ℂ)]
  push_cast; ring

/-- Alternating signs of the derivatives of the logarithm at zero. -/
theorem LYLimit.cumulant_sign (h : LYLimit p f) (n : ℕ) :
    0 ≤ (-1) ^ n * (iteratedDeriv (2 * n + 1) (logDeriv f) 0).re := by
  have h1 := ((Complex.continuous_re.tendsto _).comp (h.log_iter (2 * n + 1))).const_mul ((-1 : ℝ) ^ n)
  refine ge_of_tendsto h1 ?_
  filter_upwards [h.form'] with M hM
  obtain ⟨c, hc, A, hA, hpM⟩ := hM
  show 0 ≤ (-1 : ℝ) ^ n * (iteratedDeriv (2 * n + 1) (logDeriv (p M)) 0).re
  have key : ∀ A : Multiset ℝ, (∀ a ∈ A, 0 ≤ a) → ContDiffAt ℂ (2 * n + 1 : ℕ) (fun z : ℂ =>
      (A.map fun a : ℝ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)).sum) 0 ∧
      0 ≤ (-1) ^ n * (iteratedDeriv (2 * n + 1) (fun z : ℂ =>
        (A.map fun a : ℝ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)).sum) 0).re := by
    intro A
    induction A using Multiset.induction_on with
    | empty => intro _; simp [contDiffAt_const, iteratedDeriv_const]
    | cons a A ih =>
      intro hA
      obtain ⟨h2, h3⟩ := ih fun b hb => hA b (Multiset.mem_cons_of_mem hb)
      have ha := hA a (Multiset.mem_cons_self a A)
      have h4 : ContDiffAt ℂ (2 * n + 1 : ℕ)
          (fun z : ℂ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)) 0 :=
        ContDiffAt.div (by fun_prop) (by fun_prop) (by simp)
      have e : (fun z : ℂ => ((a ::ₘ A).map fun a : ℝ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)).sum) =
          (fun z : ℂ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)) + fun z : ℂ =>
            (A.map fun a : ℝ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)).sum := by
        funext z; simp
      rw [e]
      refine ⟨h4.add h2, ?_⟩
      rw [iteratedDeriv_add h4 h2, Complex.add_re, mul_add, term_iter ha, Complex.ofReal_re]
      refine add_nonneg ?_ h3
      rw [← mul_assoc, ← mul_pow]
      have : 0 ≤ a ^ (n + 1) := pow_nonneg ha _
      norm_num; positivity
  have h5 : logDeriv (p M) =ᶠ[𝓝 0] fun z : ℂ =>
      (A.map fun a : ℝ => 2 * (a : ℂ) * z / (1 + (a : ℂ) * z ^ 2)).sum := by
    have h6 : ∀ᶠ z : ℂ in 𝓝 0, ∀ a ∈ A.toFinset, 1 + (a : ℂ) * z ^ 2 ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro a _
      exact (by fun_prop : ContinuousAt (fun z : ℂ => 1 + (a : ℂ) * z ^ 2) 0).eventually_ne (by simp)
    filter_upwards [h6] with z hz
    rw [hpM]; exact logDeriv_LP hc fun a ha => hz a (Multiset.mem_toFinset.2 ha)
  rw [h5.iteratedDeriv_eq]
  exact (key A hA).2

theorem poly_iter (P : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => P.eval z) 0 = k.factorial * P.coeff k := by
  have h1 : ∀ k, iteratedDeriv k (fun z => P.eval z) = fun z => (Polynomial.derivative^[k] P).eval z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z; exact Polynomial.deriv _
  rw [h1]
  show Polynomial.eval 0 _ = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- Gaussian domination of the moments. -/
theorem LYLimit.moments (h : LYLimit p f) (n : ℕ) :
    (iteratedDeriv (2 * n) f 0 / f 0).re ≤ (2 * n).factorial / (2 ^ n * n.factorial) *
      (iteratedDeriv 2 f 0 / f 0).re ^ n := by
  have h0 : Tendsto (fun M => p M 0) atTop (𝓝 (f 0)) := h.lim.tendsto_at (Set.mem_univ 0)
  have h1 : ∀ k, Tendsto (fun M => (iteratedDeriv k (p M) 0 / p M 0).re) atTop
      (𝓝 (iteratedDeriv k f 0 / f 0).re) := fun k =>
    (Complex.continuous_re.tendsto _).comp ((h.iter_zero k).div h0 h.ne)
  refine le_of_tendsto_of_tendsto (h1 (2 * n)) (((h1 2).pow n).const_mul _) ?_
  filter_upwards [h.form'] with M hM
  obtain ⟨c, hc, A, hA, hpM⟩ := hM
  set Q : Polynomial ℝ := (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod with hQ
  set P : Polynomial ℂ := Polynomial.C c * Polynomial.expand ℂ 2 (Q.map (algebraMap ℝ ℂ)) with hP
  have h2 : p M = fun z => P.eval z := by
    rw [hpM]; funext z
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.expand_eval, hQ,
      Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map, LP]
    simp
  have h3 : ∀ k, P.coeff (2 * k) = c * ((Q.coeff k : ℝ) : ℂ) := by
    intro k
    rw [hP, Polynomial.coeff_C_mul, mul_comm 2 k, Polynomial.coeff_expand_mul two_pos,
      Polynomial.coeff_map]; rfl
  have hQ0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have h4 : p M 0 = c := by
    rw [h2]; show P.eval 0 = c
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have := h3 0; rw [hQ0] at this; simpa using this
  have h5 : ∀ k, (iteratedDeriv (2 * k) (p M) 0 / p M 0).re = (2 * k).factorial * Q.coeff k := by
    intro k
    have : iteratedDeriv (2 * k) (p M) 0 / p M 0 = (((2 * k).factorial * Q.coeff k : ℝ) : ℂ) := by
      rw [h4, h2, poly_iter, h3]; push_cast; field_simp
    rw [this, Complex.ofReal_re]
  have h6 := h5 1
  have hQ1 : Q.coeff 1 = A.sum := by
    have : ∀ A : Multiset ℝ, (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod.coeff 0 = 1 ∧
        (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod.coeff 1 = A.sum := by
      intro A
      induction A using Multiset.induction_on with
      | empty => simp [Polynomial.coeff_one]
      | cons a A ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        set R := (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod
        have e : (1 + Polynomial.C a * Polynomial.X) * R =
          R + Polynomial.C a * (Polynomial.X * R) := by ring
        rw [e]
        constructor
        · simp [ih.1]
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
            Polynomial.coeff_X_mul, ih.1]
          have := ih.2; rw [show (1 : ℕ) = 0 + 1 from rfl] at this
          rw [this]; ring
    exact (this A).2
  rw [mul_one, hQ1] at h6
  rw [h5, h6]
  have h7 := (esymm_bound A hA n).2
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h8 : ((2 * n).factorial : ℝ) / (2 ^ n * n.factorial) * (((2 : ℕ).factorial : ℝ) * A.sum) ^ n =
      (2 * n).factorial * (A.sum ^ n / n.factorial) := by
    rw [mul_pow]; simp only [Nat.factorial_two]; push_cast; field_simp
  rw [h8]
  exact mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)

end LeeYang
