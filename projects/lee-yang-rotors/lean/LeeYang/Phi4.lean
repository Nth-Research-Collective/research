import LeeYang.Block
import LeeYang.Gauss

/-! Theorem 1.3: the Lee–Yang theorem for `|φ|⁴` models. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V B : Type u} [Fintype V] [DecidableEq V] [Fintype B]

local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

/-- The field at `x`: Gaussian part plus external field. -/
noncomputable def fieldW (A : B → V → ℝ) (h : V → Fin (m + 2) → ℂ) (χ : V ⊕ B → ES m) (x : V) :
    Fin (m + 2) → ℂ := fun j => ((∑ e, A e x * χ (Sum.inr e) j : ℝ) : ℂ) + h x j

/-- The integrand with blocks of `N⁴` rotors. -/
noncomputable def Gn (r β : V → ℝ) (A : B → V → ℝ) (N : ℕ) (h : V → Fin (m + 2) → ℂ)
    (χ : V ⊕ B → ES m) : ℂ :=
  (∏ x, gN (r x) (β x) N (χ (Sum.inl x)) (fieldW A h χ x)) *
    Complex.exp ((-∑ e, 1 / 2 * ‖χ (Sum.inr e)‖ ^ 2 : ℝ) : ℂ)

/-- The limiting integrand. -/
noncomputable def Gi (r β : V → ℝ) (A : B → V → ℝ) (h : V → Fin (m + 2) → ℂ)
    (χ : V ⊕ B → ES m) : ℂ :=
  (∏ x, Complex.exp (((-(β x * ‖χ (Sum.inl x)‖ ^ 2) -
      r x ^ 4 * ‖χ (Sum.inl x)‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) : ℝ) : ℂ) +
        ∑ j, fieldW A h χ x j * χ (Sum.inl x) j)) *
    Complex.exp ((-∑ e, 1 / 2 * ‖χ (Sum.inr e)‖ ^ 2 : ℝ) : ℂ)

omit [DecidableEq V] in
theorem Gn_lim (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {h : ι → V → Fin (m + 2) → ℂ} {h₀ : V → Fin (m + 2) → ℂ}
    (hh : Tendsto h l (𝓝 h₀)) (χ : V ⊕ B → ES m) :
    Tendsto (fun i => Gn r β A (N i) (h i) χ) l (𝓝 (Gi r β A h₀ χ)) := by
  refine Tendsto.mul_const _ (tendsto_finsetProd _ fun x _ => ?_)
  refine gN_limit hN (hr x) (β x) _ ?_
  have : Continuous fun h : V → Fin (m + 2) → ℂ => fieldW A h χ x := by
    unfold fieldW; fun_prop
  exact (this.tendsto h₀).comp hh

/-- Domination, uniformly for bounded fields. -/
theorem Gn_bound (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) (H : ℝ) :
    ∃ g : (V ⊕ B → ES m) → ℝ, Integrable g ∧ ∀ᶠ N in atTop, ∀ h : V → Fin (m + 2) → ℂ,
      (∀ x j, ‖h x j‖ ≤ H) → ∀ χ, ‖Gn r β A N h χ‖ ≤ g χ := by
  set a : ℝ := ∑ x, ∑ e, A e x ^ 2 with ha
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => sum_nonneg fun e _ => sq_nonneg _
  set δ : ℝ := 1 / (8 * (a + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose C N₀ hC hb using fun x => gN_bound (m := m) (hr x) (β x) hδ0
  set H' : ℝ := ∑ _x : V, ∑ _j : Fin (m + 2), 2 * H ^ 2 with hH'
  let c : V ⊕ B → ℝ := Sum.elim (fun _ => 1) fun _ => 1 / 4
  have hc : ∀ κ, 0 < c κ := by rintro (x | e) <;> simp [c]
  refine ⟨fun χ => (∏ x, C x) * Real.exp (δ * H') * ∏ κ, Real.exp (-(c κ) * ‖χ κ‖ ^ 2), ?_, ?_⟩
  · exact (Integrable.fintype_prod (f := fun κ (x : ES m) => Real.exp (-(c κ) * ‖x‖ ^ 2))
      fun κ => gauss_int (hc κ)).const_mul _
  · filter_upwards [eventually_all.2 fun x => eventually_ge_atTop (N₀ x)] with N hN h hh χ
    unfold Gn
    rw [norm_mul, norm_prod, Complex.norm_exp, Complex.ofReal_re]
    have h1 : ∏ x, ‖gN (r x) (β x) N (χ (Sum.inl x)) (fieldW A h χ x)‖ ≤
        ∏ x, (C x * Real.exp (-‖χ (Sum.inl x)‖ ^ 2 + δ * ∑ j, (fieldW A h χ x j).re ^ 2)) :=
      prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => hb x N (hN x) _ _
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, mul_assoc, mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (prod_nonneg fun x _ => hC x)
    set Ψ : ℝ := ∑ e, ‖χ (Sum.inr e)‖ ^ 2 with hΨ
    have hΨ0 : 0 ≤ Ψ := sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∀ x, ∑ j, (fieldW A h χ x j).re ^ 2 ≤
        2 * ((∑ e, A e x ^ 2) * Ψ) + ∑ _j : Fin (m + 2), 2 * H ^ 2 := by
      intro x
      have h3 : ∀ j, (fieldW A h χ x j).re ^ 2 ≤
          2 * ((∑ e, A e x ^ 2) * ∑ e, χ (Sum.inr e) j ^ 2) + 2 * H ^ 2 := by
        intro j
        have h4 : (fieldW A h χ x j).re = (∑ e, A e x * χ (Sum.inr e) j) + (h x j).re := by
          unfold fieldW; rw [Complex.add_re, Complex.ofReal_re]
        have h5 := sum_mul_sq_le_sq_mul_sq univ (fun e => A e x) fun e => χ (Sum.inr e) j
        have h6 : (h x j).re ^ 2 ≤ H ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hh x j)) 2
        rw [h4]
        nlinarith [sq_nonneg ((∑ e, A e x * χ (Sum.inr e) j) - (h x j).re)]
      refine (sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
      congr 4
      funext e; rw [EuclideanSpace.real_norm_sq_eq]
    have h3 : ∑ x, ∑ j, (fieldW A h χ x j).re ^ 2 ≤ 2 * (a * Ψ) + H' := by
      refine (sum_le_sum fun x _ => h2 x).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, ← sum_mul]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ0.le
    have h5 : δ * (2 * (a * Ψ)) ≤ 1 / 4 * Ψ := by
      have : δ * (2 * a) ≤ 1 / 4 := by
        rw [hδ, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc δ * (2 * (a * Ψ)) = δ * (2 * a) * Ψ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this hΨ0
    rw [Fintype.sum_sum_type, sum_add_distrib, ← mul_sum, ← mul_sum]
    simp only [c, Sum.elim_inl, Sum.elim_inr, neg_mul, one_mul, sum_neg_distrib, ← mul_sum]
    rw [← hΨ]
    linarith

omit [DecidableEq V] in
theorem Gi_cont (r β : V → ℝ) (A : B → V → ℝ) :
    Continuous fun p : (V → Fin (m + 2) → ℂ) × (V ⊕ B → ES m) => Gi r β A p.1 p.2 := by
  unfold Gi fieldW
  fun_prop

theorem Gi_bound (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) (H : ℝ) :
    ∃ g : (V ⊕ B → ES m) → ℝ, Integrable g ∧ ∀ h : V → Fin (m + 2) → ℂ,
      (∀ x j, ‖h x j‖ ≤ H) → ∀ χ, ‖Gi r β A h χ‖ ≤ g χ := by
  obtain ⟨g, hg, hb⟩ := Gn_bound (m := m) r β hr A H
  refine ⟨g, hg, fun h hh χ => ?_⟩
  have h1 := (Gn_lim (m := m) r β hr A tendsto_id (tendsto_const_nhds (x := h)) χ).norm
  exact le_of_tendsto h1 (hb.mono fun N hN => hN h hh χ)

theorem Gi_int (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) (h : V → Fin (m + 2) → ℂ) :
    Integrable (Gi r β A h) := by
  obtain ⟨g, hg, hb⟩ := Gi_bound (m := m) r β hr A (∑ x, ∑ j, ‖h x j‖)
  refine hg.mono' ((Gi_cont r β A).comp (Continuous.prodMk_right h)).aestronglyMeasurable
    (Eventually.of_forall (hb h fun x j => ?_))
  exact (single_le_sum (f := fun j => ‖h x j‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun x => ∑ j, ‖h x j‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ x))

/-- The block integral is a rotor partition function. -/
theorem Gn_exact (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) (hA : ∀ e x, 0 ≤ A e x) :
    ∀ᶠ N : ℕ in atTop, ∃ (C : ℂ) (J' : V × Fin (N ^ 4) → V × Fin (N ^ 4) → ℝ), C ≠ 0 ∧
      (∀ p q, 0 ≤ J' p q) ∧ 0 < N ∧ ∀ h : V → Fin (m + 2) → ℂ,
        ∫ χ, Gn r β A N h χ = C * Zrot J' fun q j => (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * h q.1 j := by
  classical
  have hD : (0 : ℝ) < m + 2 := by positivity
  have hN2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hp : ∀ x, ∀ᶠ N : ℕ in atTop, 0 < r x ^ 2 * (N : ℝ) ^ 2 / (m + 2) + 2 * β x := by
    intro x
    have h1 := (hN2.const_mul_atTop (show 0 < r x ^ 2 / (m + 2) by have := hr x; positivity)).eventually_gt_atTop
      (-(2 * β x))
    filter_upwards [h1] with N hN
    have : r x ^ 2 * (N : ℝ) ^ 2 / (m + 2) = r x ^ 2 / (m + 2) * (N : ℝ) ^ 2 := by ring
    rw [this]; linarith
  filter_upwards [eventually_all.2 hp, eventually_gt_atTop 0] with N hpN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let p : V ⊕ B → ℝ := Sum.elim (fun x => r x ^ 2 * (N : ℝ) ^ 2 / (m + 2) + 2 * β x) fun _ => 1
  let M : V ⊕ B → V × Fin (N ^ 4) → ℝ := Sum.elim (fun x q => if x = q.1 then r x / N else 0)
    fun e q => A e q.1 * ((m + 2) / (r q.1 * N ^ 3))
  have hp0 : ∀ κ, 0 < p κ := by
    rintro (x | e)
    · exact hpN x
    · exact one_pos
  have hM0 : ∀ κ q, 0 ≤ M κ q := by
    rintro (x | e) q
    · show 0 ≤ (if x = q.1 then r x / N else 0)
      split_ifs
      · have := hr x; positivity
      · exact le_rfl
    · have := hr q.1; exact mul_nonneg (hA e _) (by positivity)
  obtain ⟨C, hC, hG⟩ := gauss_block (m := m) p hp0 M
  refine ⟨C, fun q q' => ∑ κ, M κ q * M κ q' / p κ, hC, fun q q' => sum_nonneg fun κ _ =>
    div_nonneg (mul_nonneg (hM0 κ q) (hM0 κ q')) (hp0 κ).le, hN, fun h => ?_⟩
  rw [← hG]
  congr 1; funext χ
  have h1 : ∀ q : V × Fin (N ^ 4), (fun j => ((∑ κ, M κ q * χ κ j : ℝ) : ℂ) +
      (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * h q.1 j) = fun j =>
      ((r q.1 / N * χ (Sum.inl q.1) j : ℝ) : ℂ) +
        (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * fieldW A h χ q.1 j := by
    intro q; funext j
    rw [Fintype.sum_sum_type]
    have e1 : ∑ x, M (Sum.inl x) q * χ (Sum.inl x) j = r q.1 / N * χ (Sum.inl q.1) j := by
      rw [sum_eq_single q.1]
      · simp [M]
      · intro x _ hx; simp [M, hx]
      · simp
    have e2 : ∑ e, M (Sum.inr e) q * χ (Sum.inr e) j =
        (m + 2) / (r q.1 * N ^ 3) * ∑ e, A e q.1 * χ (Sum.inr e) j := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by simp only [M, Sum.elim_inr]; ring
    rw [e1, e2, fieldW]; push_cast; ring
  simp only [h1]
  rw [Fintype.prod_prod_type]
  simp only [prod_const, card_univ, Fintype.card_fin]
  unfold Gn gN
  simp only [mul_pow, prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]
  rw [mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  rw [Fintype.sum_sum_type]
  simp only [p, Sum.elim_inl, Sum.elim_inr]
  push_cast
  rw [neg_add]
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

theorem convex_Omega : Convex ℝ (Omega m) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; simpa using hy
  rcases hb.eq_or_lt with rfl | hb
  · have : a = 1 := by linarith
    subst this; simpa using hx
  have h1 := Omega_add (Omega_smul hx ha) (Omega_smul hy hb)
  convert h1 using 1
  ext j; simp [Complex.real_smul]

theorem isOpen_Omega : IsOpen (Omega m) := by
  unfold Omega
  exact isOpen_lt (by fun_prop) (by fun_prop)

/-- Nonvanishing for the linearized `|φ|⁴` integral. -/
theorem Gi_ne_zero (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) (hA : ∀ e x, 0 ≤ A e x)
    (h : V → Fin (m + 2) → ℂ) (hh : ∀ x, h x ∈ Omega m) : ∫ χ, Gi r β A h χ ≠ 0 := by
  let e : Fin (m + 2) → ℂ := fun j => if j = 0 then 1 else 0
  have he : e ∈ Omega m := by
    rw [mem_Omega_iff]; simp [e]
  -- the segment from `e` to `h`
  let f : ℂ → V → Fin (m + 2) → ℂ := fun z x j => e j + z * (h x j - e j)
  have hfc : Continuous f := by simp only [f]; fun_prop
  let U : Set ℂ := {z | ∀ x, f z x ∈ Omega m}
  have hUo : IsOpen U := by
    have : U = ⋂ x, (fun z => f z x) ⁻¹' Omega m := by ext z; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun x => isOpen_Omega.preimage ((continuous_apply x).comp hfc)
  have hUc : Convex ℝ U := by
    intro z hz w hw a b ha hb hab x
    have h1 := convex_Omega (hz x) (hw x) ha hb hab
    convert h1 using 1
    funext j
    simp only [f, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination (-(e j)) * this
  have h0U : (0 : ℂ) ∈ U := fun x => by
    have : f 0 x = e := by funext j; simp [f]
    rw [this]; exact he
  have h1U : (1 : ℂ) ∈ U := fun x => by
    have : f 1 x = h x := by funext j; simp [f]
    rw [this]; exact hh x
  -- joint convergence
  have hloc : ∀ z₀ : ℂ, ∃ H : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ x j, ‖f z x j‖ ≤ H := by
    intro z₀
    have hc : Continuous fun z => ∑ x, ∑ j, ‖f z x j‖ := by simp only [f]; fun_prop
    refine ⟨(∑ x, ∑ j, ‖f z₀ x j‖) + 1, ?_⟩
    filter_upwards [(hc.tendsto z₀).eventually_le_const (lt_add_one _)] with z hz x j
    exact ((single_le_sum (f := fun j => ‖f z x j‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun x => ∑ j, ‖f z x j‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
        (mem_univ x))).trans hz
  have hmeas : ∀ N z, AEStronglyMeasurable (Gn (m := m) r β A N (f z)) := by
    intro N z
    have hphi : Continuous (phiC (m := m)) := by
      unfold phiC
      refine cont_integral (sigma m) (F := fun (v : Fin (m + 2) → ℂ) (s : Sph m) => Complex.exp (dot v (cvec s))) ?_
      unfold dot
      simp only [cvec_co]
      have : ∀ j, Continuous fun p : (Fin (m + 2) → ℂ) × Sph m => co p.2 j := fun j =>
        (continuous_co0 j).comp continuous_snd
      fun_prop
    have : Continuous (Gn (m := m) r β A N (f z)) := by
      unfold Gn gN fieldW
      refine Continuous.mul (continuous_finsetProd _ fun x _ => Continuous.pow (Continuous.mul
        (hphi.comp ?_) ?_) _) ?_ <;> fun_prop
    exact this.aestronglyMeasurable
  have hjoint : ∀ z₀ : ℂ, Tendsto (fun y : ℕ × ℂ => ∫ χ, Gn r β A y.1 (f y.2) χ) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (∫ χ, Gi r β A (f z₀) χ)) := by
    intro z₀
    obtain ⟨H, hH⟩ := hloc z₀
    obtain ⟨g, hg, hb⟩ := Gn_bound (m := m) r β hr A H
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun y => hmeas y.1 y.2) ?_ hg (Eventually.of_forall fun χ => ?_)
    · filter_upwards [hb.prod_mk hH] with y hy
      exact Eventually.of_forall fun χ => hy.1 _ hy.2 χ
    · exact Gn_lim r β hr A tendsto_fst ((hfc.tendsto z₀).comp tendsto_snd) χ
  have hFc : ∀ z₀ : ℂ, Tendsto (fun z => ∫ χ, Gi r β A (f z) χ) (𝓝 z₀) (𝓝 (∫ χ, Gi r β A (f z₀) χ)) := by
    intro z₀
    obtain ⟨H, hH⟩ := hloc z₀
    obtain ⟨g, hg, hb⟩ := Gi_bound (m := m) r β hr A H
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun z => (Gi_int r β hr A (f z)).aestronglyMeasurable) ?_ hg
      (Eventually.of_forall fun χ => ?_)
    · filter_upwards [hH] with z hz
      exact Eventually.of_forall fun χ => hb _ hz χ
    · exact (((Gi_cont r β A).comp (Continuous.prodMk_left χ)).tendsto (f z₀)).comp (hfc.tendsto z₀)
  have htlu : TendstoLocallyUniformlyOn (fun N z => ∫ χ, Gn r β A N (f z) χ)
      (fun z => ∫ χ, Gi r β A (f z) χ) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z₀ _
    have t1 := (hFc z₀).comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z₀))
    have t2 := (t1.prodMk_nhds (hjoint z₀)).mono_right (nhds_le_uniformity _)
    exact t2.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  have hex := Gn_exact (m := m) r β hr A hA
  have hdiff : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ (fun z => ∫ χ, Gn r β A N (f z) χ) U := by
    filter_upwards [hex] with N hN
    obtain ⟨C, J', _, _, _, h4⟩ := hN
    simp only [h4]
    refine Differentiable.differentiableOn (Differentiable.const_mul (fun z => ?_) C)
    have := hasDerivAt_field J' (fun (q : V × Fin (N ^ 4)) j => (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * e j)
      (fun q j => (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * (h q.1 j - e j)) (A := fun _ => 1) continuous_const z
    simp only [one_mul] at this
    have h5 := this.differentiableAt
    have e1 : ∀ z, Zrot J' (fun (q : V × Fin (N ^ 4)) j =>
        (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * f z q.1 j) =
        ∫ s, Complex.exp (Ec J' (fun (q : V × Fin (N ^ 4)) j => (((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * e j +
          z * ((((m + 2) / (r q.1 * N ^ 3) : ℝ) : ℂ) * (h q.1 j - e j))) s)
          ∂(Measure.pi fun _ => sigma m) := by
      intro z
      rw [← Zrot_def]
      congr 1; funext q j; simp only [f]; ring
    simp only [e1]
    exact h5
  have hnz : ∀ᶠ N : ℕ in atTop, ∀ z ∈ U, ∫ χ, Gn r β A N (f z) χ ≠ 0 := by
    filter_upwards [hex] with N hN z hz
    obtain ⟨C, J', h1, h2, h3, h4⟩ := hN
    rw [h4]
    refine mul_ne_zero h1 (main_ne_zero J' h2 _ fun q => ?_)
    have hN' : (0 : ℝ) < N := by exact_mod_cast h3
    exact Omega_smul (hz q.1) (show 0 < (m + 2) / (r q.1 * (N : ℝ) ^ 3) by have := hr q.1; positivity)
  intro hzero
  have hall := hurwitz hUo hUc.isPreconnected htlu hdiff hnz h1U (by
    have : f 1 = h := by funext x j; simp [f]
    simpa only [this] using hzero) 0 h0U
  -- positivity in the real field `e`
  have hreal : ∀ χ : V ⊕ B → ES m, Gi r β A (f 0) χ = ((Real.exp ((∑ x, ((-(β x * ‖χ (Sum.inl x)‖ ^ 2) -
      r x ^ 4 * ‖χ (Sum.inl x)‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4))) + ∑ j, ((∑ e, A e x * χ (Sum.inr e) j) +
        if j = 0 then 1 else 0) * χ (Sum.inl x) j)) + -∑ e, 1 / 2 * ‖χ (Sum.inr e)‖ ^ 2) : ℝ) : ℂ) := by
    intro χ
    unfold Gi
    rw [← Complex.exp_sum, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [fieldW, f, e, zero_mul, add_zero]; split_ifs <;> push_cast <;> rfl
  have hint := Gi_int (m := m) r β hr A (f 0)
  have hpos := integral_exp_pos (μ := (volume : Measure (V ⊕ B → ES m))) (f := fun χ =>
    (∑ x, ((-(β x * ‖χ (Sum.inl x)‖ ^ 2) -
      r x ^ 4 * ‖χ (Sum.inl x)‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4))) + ∑ j, ((∑ e, A e x * χ (Sum.inr e) j) +
        if j = 0 then 1 else 0) * χ (Sum.inl x) j)) + -∑ e, 1 / 2 * ‖χ (Sum.inr e)‖ ^ 2) (by
    have := hint.re
    refine this.congr (Eventually.of_forall fun χ => ?_)
    show (Gi r β A (f 0) χ).re = _
    rw [hreal, Complex.ofReal_re])
  simp only [hreal] at hall
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hall
  exact hpos.ne' hall

/-- Integrating out the Gaussian vectors on the bonds. -/
theorem Gi_eval (r β : V → ℝ) (hr : ∀ x, 0 < r x) (A : B → V → ℝ) (h : V → Fin (m + 2) → ℂ) :
    ∃ C : ℂ, ∫ χ : V ⊕ B → ES m, Gi r β A h χ = C * ∫ φ : V → ES m, Complex.exp
      (((∑ x, (-(β x * ‖φ x‖ ^ 2) - r x ^ 4 * ‖φ x‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4))) : ℝ) : ℂ) +
        ((1 / 2 * ∑ e, ‖∑ x, A e x • φ x‖ ^ 2 : ℝ) : ℂ) + ∑ x, ∑ j, h x j * φ x j) := by
  set C₁ : ℂ := ∏ _e : B, ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ (ES m) : ℂ) / 2) with hC₁
  refine ⟨C₁, ?_⟩
  have hmp := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : V ⊕ B => ES m)
  have h1 := hmp.integral_comp (MeasurableEquiv.sumPiEquivProdPi fun _ : V ⊕ B => ES m).symm.measurableEmbedding
    (Gi r β A h)
  have hint := (hmp.integrable_comp_emb
    (MeasurableEquiv.sumPiEquivProdPi fun _ : V ⊕ B => ES m).symm.measurableEmbedding).2 (Gi_int r β hr A h)
  rw [← h1, Measure.volume_eq_prod]
  refine (integral_prod _ hint).trans ?_
  rw [← integral_const_mul]
  congr 1; funext φ
  have h2 : ∀ ψ : B → ES m, Gi r β A h ((MeasurableEquiv.sumPiEquivProdPi fun _ : V ⊕ B => ES m).symm (φ, ψ)) =
      Complex.exp (((∑ x, (-(β x * ‖φ x‖ ^ 2) - r x ^ 4 * ‖φ x‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4))) : ℝ) : ℂ) +
        ∑ x, ∑ j, h x j * φ x j) * ∏ e, Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖ψ e‖ ^ 2 +
          1 * ((inner ℝ (∑ x, A e x • φ x) (ψ e) : ℝ) : ℂ)) := by
    intro ψ
    show (∏ x, Complex.exp (((-(β x * ‖φ x‖ ^ 2) - r x ^ 4 * ‖φ x‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) : ℝ) : ℂ) +
      ∑ j, (((∑ e, A e x * ψ e j : ℝ) : ℂ) + h x j) * φ x j)) *
      Complex.exp ((-∑ e, 1 / 2 * ‖ψ e‖ ^ 2 : ℝ) : ℂ) = _
    have h3 : ∑ e, inner ℝ (∑ x, A e x • φ x) (ψ e) = ∑ x, ∑ j, (∑ e, A e x * ψ e j) * φ x j := by
      simp only [sum_inner, inner_smul_left, conj_trivial, PiLp.inner_apply, RCLike.inner_apply, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun e _ => by ring
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [sum_add_distrib, one_mul, add_mul]
    rw [← Complex.ofReal_sum univ fun e => inner ℝ (∑ x, A e x • φ x) (ψ e), h3]
    push_cast
    simp only [neg_mul, sum_neg_distrib]; ring
  simp only [Function.comp, h2]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (fun e (x : ES m) =>
    Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + 1 * ((inner ℝ (∑ x, A e x • φ x) x : ℝ) : ℂ)))]
  have h4 : ∀ e, ∫ x : ES m, Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 +
      1 * ((inner ℝ (∑ x, A e x • φ x) x : ℝ) : ℂ)) =
      ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ (ES m) : ℂ) / 2) *
        Complex.exp ((1 / 2 * ‖∑ x, A e x • φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro e
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ES m) (b := ((1 / 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; norm_num) 1]
    congr 2; push_cast; ring
  simp only [h4, prod_mul_distrib]
  rw [← hC₁, ← Complex.exp_sum, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [mul_sum]; push_cast; ring

/-- **Theorem 1.3.** -/
theorem phi4_ne_zero (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (lam b : V → ℝ) (hlam : ∀ x, 0 < lam x)
    (h : V → Fin (m + 2) → ℂ) (hh : ∀ x, h x ∈ Omega m) :
    ∫ φ : V → ES m, Complex.exp (((-∑ x, (lam x * ‖φ x‖ ^ 4 + b x * ‖φ x‖ ^ 2) +
      1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, φ x j * φ y j) : ℝ) : ℂ) +
      ∑ x, ∑ j, h x j * φ x j) ≠ 0 := by
  have hD : (0 : ℝ) < m + 2 := by positivity
  let r : V → ℝ := fun x => Real.sqrt (Real.sqrt (4 * (m + 2) ^ 2 * (m + 4) * lam x))
  have hr : ∀ x, 0 < r x := fun x => by
    have := hlam x; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hr4 : ∀ x, r x ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) = lam x := by
    intro x
    have := hlam x
    have h1 : r x ^ 4 = 4 * (m + 2) ^ 2 * (m + 4) * lam x := by
      show Real.sqrt _ ^ 4 = _
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    rw [h1]; field_simp
  let c : V × V → ℝ := fun e => if e.1 = e.2 then 0 else 1 / 2 * J e.1 e.2
  have hc : ∀ e, 0 ≤ c e := fun e => by
    show 0 ≤ (if e.1 = e.2 then (0 : ℝ) else 1 / 2 * J e.1 e.2)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hJ _ _)
  let A : V × V → V → ℝ := fun e x => Real.sqrt (c e) * ((if x = e.1 then 1 else 0) + if x = e.2 then 1 else 0)
  have hA : ∀ e x, 0 ≤ A e x := fun e x => mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
  let β : V → ℝ := fun x => b x + 1 / 2 * (∑ y, c (x, y) + ∑ y, c (y, x))
  have h1 := Gi_ne_zero (m := m) r β hr A hA h hh
  obtain ⟨C, hC⟩ := Gi_eval (m := m) r β hr A h
  rw [hC] at h1
  refine fun h0 => right_ne_zero_of_mul h1 (Eq.trans ?_ h0)
  congr 1; funext φ
  rw [← Complex.ofReal_add]
  congr 3
  have h2 : ∀ e : V × V, ‖∑ x, A e x • φ x‖ ^ 2 = c e * (‖φ e.1‖ ^ 2 + ‖φ e.2‖ ^ 2 + 2 * ∑ j, φ e.1 j * φ e.2 j) := by
    intro e
    have h3 : ∑ x, A e x • φ x = Real.sqrt (c e) • (φ e.1 + φ e.2) := by
      simp only [A, mul_smul, add_smul, ← smul_sum, sum_add_distrib, ite_smul, one_smul, zero_smul,
        sum_ite_eq', mem_univ, if_true]
    have h4 : inner ℝ (φ e.1) (φ e.2) = ∑ j, φ e.1 j * φ e.2 j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h3, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hc e),
      norm_add_sq_real, h4]; ring
  simp only [h2]
  have h5 : ∑ e : V × V, c e * (‖φ e.1‖ ^ 2 + ‖φ e.2‖ ^ 2 + 2 * ∑ j, φ e.1 j * φ e.2 j) =
      (∑ x, (∑ y, c (x, y) + ∑ y, c (y, x)) * ‖φ x‖ ^ 2) +
        ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, φ x j * φ y j) := by
    simp only [mul_add, sum_add_distrib, Fintype.sum_prod_type, add_mul]
    congr 1
    · congr 1
      · exact sum_congr rfl fun x _ => by rw [sum_mul]
      · rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [sum_mul]
    · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [c]; split_ifs <;> ring
  rw [h5, mul_add (1 / 2 : ℝ), ← add_assoc]
  congr 1
  rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h6 : r x ^ 4 * ‖φ x‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) = lam x * ‖φ x‖ ^ 4 := by
    rw [← hr4 x]; ring
  rw [h6]; simp only [β]; ring

end LeeYang
