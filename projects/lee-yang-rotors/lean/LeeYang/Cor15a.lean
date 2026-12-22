import LeeYang.Cor14

/-! Corollary 1.5 (a): the complex magnetization stays in the closed tube. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem re_logDeriv_nonneg (p : Polynomial ℂ) (hz : ∀ z : ℂ, 0 < z.re → p.eval z ≠ 0) (z : ℂ)
    (hzr : 0 < z.re) : 0 ≤ (p.derivative.eval z / p.eval z).re := by
  set q : Polynomial ℂ := p.comp (Polynomial.C (-Complex.I) * Polynomial.X) with hq
  have hqe : ∀ w, q.eval w = p.eval (-Complex.I * w) := fun w => by simp [hq]
  have hz1 : -Complex.I * (Complex.I * z) = z := by
    rw [← mul_assoc]; simp
  have h1 := im_logDeriv_nonpos q (fun w hw => by
    rw [hqe]; exact hz _ (by simpa using hw)) (Complex.I * z) (by simpa using hzr.le)
    (by rw [hqe, hz1]; exact hz z hzr)
  have h2 : q.derivative.eval (Complex.I * z) = -Complex.I * p.derivative.eval z := by
    rw [hq, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hz1,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  rw [h2, hqe, hz1, mul_div_assoc] at h1
  simpa using h1

section
variable {B S : Type*} [Fintype B] [Fintype S]

/-- Locally uniform convergence along an affine line of parameters. -/
theorem CData.tlu_affine (d : CData m V B S) (hd : d.Good) (α β : S → ℂ) (U : Set ℂ) :
    TendstoLocallyUniformlyOn (fun M z => d.I M fun j => α j + z * β j)
      (fun z => d.Z fun j => α j + z * β j) atTop U := by
  let b : ℝ → ℝ := fun r => ∑ e, d.c e + ∑ j, (‖α j‖ + max r 0 * ‖β j‖) * (m + 2)
  have hs : 0 ≤ ∑ e, d.c e := sum_nonneg fun e _ => hd.hc e
  have hb0 : ∀ r, 0 ≤ b r := fun r => add_nonneg hs (sum_nonneg fun j _ => by positivity)
  have hbm : Monotone b := by
    intro r r' hr
    refine add_le_add_right (sum_le_sum fun j _ => ?_) _
    have := mul_le_mul_of_nonneg_right (max_le_max hr (le_refl (0 : ℝ))) (norm_nonneg (β j))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmon : ∀ r r', 0 ≤ r → r ≤ r' → r ^ 2 * Real.exp (2 * r) ≤ r' ^ 2 * Real.exp (2 * r') := by
    intro r r' h0 h1
    exact mul_le_mul (pow_le_pow_left₀ h0 h1 2) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _).le (by positivity)
  refine tlu_of_bound (h := fun r => b r ^ 2 * Real.exp (2 * b r))
    (fun r r' hr => hmon _ _ (hb0 r) (hbm hr)) U fun M hM z => ?_
  refine (d.approx hd (fun j => α j + z * β j) hM).trans
    (div_le_div_of_nonneg_right (hmon _ _ ?_ ?_) (Nat.cast_nonneg _))
  · exact add_nonneg hs (sum_nonneg fun j _ => by positivity)
  · refine add_le_add_right (sum_le_sum fun j _ => ?_) _
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [max_eq_left (norm_nonneg z), ← norm_mul]
    exact norm_add_le _ _

theorem CData.I_poly (d : CData m V B S) (M : ℕ) (α β : S → ℂ) :
    ∃ p : Polynomial ℂ, ∀ z, p.eval z = d.I M fun j => α j + z * β j := by
  have h1 : PolyC fun (z : ℂ) (s : V → Sph m) => (d.P M).G (fun j => (α j + z * β j) / M) s := by
    unfold PData.G
    refine PolyC.mul (polyC_const (continuous_finsetProd _ fun e _ => ?_))
      (polyC_prod _ fun x _ => PolyC.pow ?_ _)
    · exact (continuous_const.add (continuous_const.mul (continuous_bform _ _ _))).pow _
    · exact (polyC_lin (a := fun s : V → Sph m => 1 + α x / M * gform ((d.P M).v x) (cvec (s ((d.P M).x x))))
        (b := fun s => β x / M * gform ((d.P M).v x) (cvec (s ((d.P M).x x))))
        (continuous_const.add (continuous_const.mul (continuous_gform _ _)))
        (continuous_const.mul (continuous_gform _ _))).congr fun z s => by ring
  obtain ⟨p, hp⟩ := h1.integral
  exact ⟨p, fun z => hp z⟩
end

/-- The vector `g = (1, i v)`. -/
def gvec (v : Fin (m + 1) → ℝ) : Fin (m + 2) → ℂ := Fin.cons 1 fun i => Complex.I * v i

theorem dot_gvec (v : Fin (m + 1) → ℝ) (s : Fin (m + 2) → ℂ) : dot (gvec v) s = gform v s := by
  unfold dot gvec gform
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, mul_sum, mul_assoc]

theorem exC_deriv (J : V → V → ℝ) (h k : V → Fin (m + 2) → ℂ) (z : ℂ) :
    logDeriv (fun z => Zrot J fun x j => h x j + z * k x j) z =
      exC J (fun x j => h x j + z * k x j) fun s => ∑ x, dot (k x) (cvec (s x)) := by
  have h1 := hasDerivAt_field J h k (A := fun _ => 1) continuous_const z
  simp only [one_mul] at h1
  rw [logDeriv_apply, exC]
  congr 1
  exact h1.deriv

/-- The main step: `Re (g · ⟨s_x⟩_h) ≥ 0` for `g = (1, i v)`, `|v| ≤ 1`. -/
theorem re_gform_nonneg (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → Fin (m + 2) → ℂ)
    (hh : ∀ x, h x ∈ Omega m) (x₀ : V) (v : Fin (m + 1) → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) :
    0 ≤ (exC J h fun s => gform v (cvec (s x₀))).re := by
  -- a small step back
  obtain ⟨η, hη, hη2⟩ : ∃ η : ℝ, 0 < η ∧ (fun j => h x₀ j - η * gvec v j) ∈ Omega m := by
    have hc : ContinuousAt (fun η : ℝ => (h x₀ 0 - η * gvec v 0).re -
        Real.sqrt (∑ i : Fin (m + 1), (h x₀ i.succ - η * gvec v i.succ).im ^ 2)) 0 := by
      fun_prop
    have h0 : 0 < (fun η : ℝ => (h x₀ 0 - η * gvec v 0).re -
        Real.sqrt (∑ i : Fin (m + 1), (h x₀ i.succ - η * gvec v i.succ).im ^ 2)) 0 := by
      have : Real.sqrt (∑ i : Fin (m + 1), (h x₀ i.succ).im ^ 2) < (h x₀ 0).re := hh x₀
      simpa using this
    have h1 := (hc.eventually (lt_mem_nhds h0)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨η, h2, h3⟩ := (h1.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨η, h3, sub_pos.1 h2⟩
  let h' : V → Fin (m + 2) → ℂ := fun x j => h x j - if x = x₀ then η * gvec v j else 0
  let k : V → Fin (m + 2) → ℂ := fun x j => if x = x₀ then gvec v j else 0
  have hh' : ∀ x, h' x ∈ Omega m := by
    intro x
    by_cases hx : x = x₀
    · subst hx; simpa [h'] using hη2
    · simpa [h', hx] using hh x
  have hsum : (fun x j => h' x j + (η : ℂ) * k x j) = h := by
    funext x j; simp only [h', k]; split_ifs <;> ring
  obtain ⟨B, hB, a, b, c, R, h1, h2, h3⟩ := exists_bonds J hJ
    (fun x y => J x y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (fun x y u => iso_norm _ u)
  choose ζ w h4 h5 h6 using fun x => tube_decomp (hh' x)
  let d : CData m V B (Option (V × DIdx m)) := ⟨a, b, c, R, fun p => p.elim x₀ Prod.fst,
    fun p => p.elim v fun q => w q.1 q.2⟩
  have hd : d.Good := ⟨h1, h2, fun p => by cases p with
    | none => exact hv
    | some q => exact h5 _ _⟩
  let α : Option (V × DIdx m) → ℂ := fun p => p.elim 0 fun q => ζ q.1 q.2
  let β : Option (V × DIdx m) → ℂ := fun p => p.elim 1 fun _ => 0
  have hZ : ∀ z, d.Z (fun j => α j + z * β j) = Zrot J fun x j => h' x j + z * k x j := by
    intro z
    rw [Zrot_eq]
    unfold Zan CData.Z
    congr 1; funext s; congr 1
    rw [h3, CData.H]
    congr 1
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    show (0 + z * 1) * gform v (cvec (s x₀)) + ∑ x, ∑ y, (ζ x y + z * 0) * gform (w x y) (cvec (s x)) = _
    have e1 : ∀ x, dot (fun j => h' x j + z * k x j) (cvec (s x)) =
        dot (h' x) (cvec (s x)) + if x = x₀ then z * gform v (cvec (s x₀)) else 0 := by
      intro x
      rw [← dot_gvec]
      unfold dot
      split_ifs with hx
      · subst hx
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by simp only [k, if_true]; ring
      · rw [add_zero]
        exact sum_congr rfl fun j _ => by simp only [k, if_neg hx]; ring
    simp only [e1, sum_add_distrib, sum_ite_eq', mem_univ, if_true, zero_add, mul_one, mul_zero,
      add_zero, h6]
    ring
  choose p hp using fun M => d.I_poly M α β
  have htlu := d.tlu_affine hd α β Set.univ
  simp only [← hp, hZ] at htlu
  have hne : Zrot J (fun x j => h' x j + (η : ℂ) * k x j) ≠ 0 := by
    rw [hsum]; exact main_ne_zero J hJ h hh
  have hlim := Complex.logDeriv_tendsto isOpen_univ (Set.mem_univ (η : ℂ)) htlu
    (Eventually.of_forall fun M => (p M).differentiable.differentiableOn) hne
  rw [exC_deriv, hsum] at hlim
  have hk : ∀ s : V → Sph m, ∑ x, dot (k x) (cvec (s x)) = gform v (cvec (s x₀)) := by
    intro s
    rw [sum_eq_single x₀]
    · rw [← dot_gvec]; simp [k, dot]
    · intro x _ hx; simp [k, hx, dot]
    · simp
  simp only [hk] at hlim
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) ?_
  filter_upwards [d.good_P hd] with M hM
  show 0 ≤ (logDeriv (fun z => (p M).eval z) (η : ℂ)).re
  rw [logDeriv_apply, Polynomial.deriv]
  refine re_logDeriv_nonneg (p M) (fun z hz => ?_) η (by simpa using hη)
  rw [hp]
  refine d.I_ne hM.1 hM.2 _ fun j => ?_
  cases j with
  | none => simpa [α, β] using hz
  | some q => simpa [α, β] using h4 q.1 q.2

/-- The expectation of the spin at `x` in a complex field, `⟨s_x⟩_h ∈ ℂ^D`. -/
noncomputable def mvec (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (x : V) : Fin (m + 2) → ℂ :=
  fun j => exC J h fun s => cvec (s x) j

/-- `⟨s_x⟩_h` is the gradient of `log Z` with respect to `h_x`. -/
theorem mvec_grad (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (x : V) (j : Fin (m + 2)) :
    logDeriv (fun z => Zrot J fun y i => h y i + z * if y = x ∧ i = j then 1 else 0) 0 =
      mvec J h x j := by
  have h1 := exC_deriv J h (fun y i => if y = x ∧ i = j then 1 else 0) 0
  rw [h1]
  simp only [zero_mul, add_zero]
  unfold mvec
  congr 1; funext s
  rw [sum_eq_single x]
  · simp [dot]
  · intro y _ hy; simp [dot, hy]
  · simp

theorem exC_lin (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) {ι : Type*} (t : Finset ι) (a : ι → ℂ)
    {A : ι → (V → Sph m) → ℂ} (hA : ∀ i, Continuous (A i)) :
    exC J h (fun s => ∑ i ∈ t, a i * A i s) = ∑ i ∈ t, a i * exC J h (A i) := by
  unfold exC
  simp only [mul_div_assoc', ← sum_div]
  congr 1
  simp only [sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => integral_const_mul _ _
  · intro i _
    exact (integrable_spins ((hA i).mul (Complex.continuous_exp.comp (Ec_cont J h)))).const_mul _

theorem closure_Omega {w : Fin (m + 2) → ℂ}
    (hw : Real.sqrt (∑ i : Fin (m + 1), (w i.succ).im ^ 2) ≤ (w 0).re) : w ∈ closure (Omega m) := by
  have h1 : Tendsto (fun ε : ℝ => fun j => w j + (ε : ℂ) * (if j = 0 then 1 else 0)) (𝓝[>] 0) (𝓝 w) := by
    have h2 : Continuous fun ε : ℝ => fun j => w j + (ε : ℂ) * (if j = 0 then 1 else 0) := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h3
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  show Real.sqrt _ < _
  simp only [Fin.succ_ne_zero, if_false, mul_zero, add_zero, if_true, mul_one, Complex.add_re,
    Complex.ofReal_re]
  linarith

/-- **Corollary 1.5(a)**: `⟨s_x⟩_h` lies in the closure of `Ω`. -/
theorem mag_closure (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → Fin (m + 2) → ℂ)
    (hh : ∀ x, h x ∈ Omega m) (x : V) : mvec J h x ∈ closure (Omega m) := by
  set w := mvec J h x with hw
  have key : ∀ v : Fin (m + 1) → ℝ, ∑ i, v i ^ 2 ≤ 1 → ∑ i, v i * (w i.succ).im ≤ (w 0).re := by
    intro v hv
    have h1 := re_gform_nonneg J hJ h hh x v hv
    have h2 : (exC J h fun s => gform v (cvec (s x))) = ∑ j, gvec v j * w j := by
      rw [hw]; unfold mvec
      rw [← exC_lin J h univ (gvec v) fun j => continuous_cvec_apply x j]
      congr 1; funext s; rw [← dot_gvec]; rfl
    have h3 : ∑ j, gvec v j * w j = gform v w := dot_gvec v w
    rw [h2, h3, gform, Complex.add_re, Complex.re_sum] at h1
    have h4 : ∀ i, (Complex.I * (v i : ℂ) * w i.succ).re = -(v i * (w i.succ).im) := by
      intro i; simp
    simp only [h4, sum_neg_distrib] at h1
    linarith
  refine closure_Omega ?_
  set N := Real.sqrt (∑ i : Fin (m + 1), (w i.succ).im ^ 2) with hN
  have hN2 : N ^ 2 = ∑ i : Fin (m + 1), (w i.succ).im ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using key 0 (by simp)
  · have h1 := key (fun i => (w i.succ).im / N) (by
      simp only [div_pow, ← sum_div]; rw [← hN2, div_self (by positivity)])
    have h2 : ∑ i : Fin (m + 1), (w i.succ).im / N * (w i.succ).im = N := by
      have : ∀ i : Fin (m + 1), (w i.succ).im / N * (w i.succ).im = (w i.succ).im ^ 2 / N := fun i => by ring
      simp only [this, ← sum_div]; rw [← hN2]; field_simp
    rwa [h2] at h1

end LeeYang
