import LeeYang.Spread

/-! Holomorphic logarithms on the right half-plane, and a convergence theorem that replaces the
theorems of Montel and Vitali. -/

open Set Filter Topology Complex

namespace LeeYang

theorem convex_RHP : Convex ℝ RHP := convex_halfSpace_re_gt 0

/-- A primitive on the right half-plane. -/
theorem exists_primitive {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g RHP) :
    ∃ G : ℂ → ℂ, ∀ z ∈ RHP, HasDerivAt G (g z) z := by
  -- transport to the unit disc by the Cayley transform `ζ = (z - 1) / (z + 1)`
  let c : ℂ → ℂ := fun ζ => (1 + ζ) / (1 - ζ)
  have hne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := by
    intro ζ hζ h
    have : ζ = 1 := (sub_eq_zero.1 h).symm
    rw [this, mem_ball_zero_iff, norm_one] at hζ; exact lt_irrefl _ hζ
  have hc : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, c ζ ∈ RHP := by
    intro ζ hζ
    have h1 : c ζ = ((1 + ζ) * (starRingEnd ℂ) (1 - ζ)) / ((Complex.normSq (1 - ζ) : ℝ) : ℂ) := by
      rw [← Complex.mul_conj]
      have := hne ζ hζ
      have h2 : (starRingEnd ℂ) (1 - ζ) ≠ 0 := (map_ne_zero _).2 this
      simp only [c]; field_simp
    show 0 < (c ζ).re
    rw [h1, Complex.div_ofReal_re]
    refine div_pos ?_ (Complex.normSq_pos.2 (hne ζ hζ))
    have h3 : ‖ζ‖ ^ 2 < 1 := by
      rw [mem_ball_zero_iff] at hζ
      nlinarith [norm_nonneg ζ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    simp [Complex.mul_re]; nlinarith
  have hcd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, HasDerivAt c (2 / (1 - ζ) ^ 2) ζ := by
    intro ζ hζ
    refine (((hasDerivAt_id ζ).const_add 1).div ((hasDerivAt_id ζ).const_sub 1) (hne ζ hζ)).congr_deriv ?_
    simp only [id]; ring
  have hd : DifferentiableOn ℂ (fun ζ => g (c ζ) * (2 / (1 - ζ) ^ 2)) (Metric.ball 0 1) := by
    intro ζ hζ
    have h1 := (hg.differentiableAt (isOpen_RHP.mem_nhds (hc ζ hζ))).comp ζ (hcd ζ hζ).differentiableAt
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ => 2 / (1 - ζ) ^ 2) ζ :=
      (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 (hne ζ hζ))
    exact (h1.mul h2).differentiableWithinAt
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  refine ⟨fun z => G ((z - 1) / (z + 1)), fun z hz => ?_⟩
  have hz' : 0 < z.re := hz
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hb : (z - 1) / (z + 1) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 hz1)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  have h1 : HasDerivAt (fun z : ℂ => (z - 1) / (z + 1)) (2 / (z + 1) ^ 2) z := by
    refine (((hasDerivAt_id z).sub_const 1).div ((hasDerivAt_id z).add_const 1) hz1).congr_deriv ?_
    simp only [id]; ring
  have h2 : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by field_simp; ring
  have h3 : c ((z - 1) / (z + 1)) = z := by
    simp only [c]; rw [h2]; field_simp; ring
  have h4 := (hG _ hb).comp z h1
  refine h4.congr_deriv ?_
  show g (c ((z - 1) / (z + 1))) * (2 / (1 - (z - 1) / (z + 1)) ^ 2) * (2 / (z + 1) ^ 2) = g z
  rw [h3, h2]; field_simp; try ring

/-- The holomorphic logarithm on the half-plane that is real on the positive axis. -/
theorem exists_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∀ z ∈ RHP, f z ≠ 0)
    (hr : ∀ x : ℝ, 0 < x → ∃ r : ℝ, 0 < r ∧ f x = r) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L RHP ∧ (∀ z ∈ RHP, Complex.exp (L z) = f z) ∧
      ∀ x : ℝ, 0 < x → L x = (Real.log ‖f x‖ : ℂ) := by
  have hfd : Differentiable ℂ (deriv f) := (hf.contDiff (n := 2)).differentiable_deriv_two
  obtain ⟨G, hG⟩ := exists_primitive (g := fun z => deriv f z / f z)
    (hfd.differentiableOn.div hf.differentiableOn hne)
  have hval : ∀ x : ℝ, 0 < x → Complex.log (f x) = (Real.log ‖f x‖ : ℂ) := by
    intro x hx
    obtain ⟨r, hr0, hrx⟩ := hr x hx
    rw [hrx, ← Complex.ofReal_log hr0.le, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h1 : (1 : ℂ) ∈ RHP := by show 0 < (1 : ℂ).re; simp
  set c := Complex.log (f 1) - G 1 with hc
  have hL : ∀ z ∈ RHP, HasDerivAt (fun z => G z + c) (deriv f z / f z) z := fun z hz => (hG z hz).add_const c
  refine ⟨fun z => G z + c, fun z hz => (hL z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · -- `f · exp(-L)` is constant
    have hd : ∀ z ∈ RHP, HasDerivAt (fun z => f z * Complex.exp (-(G z + c))) 0 z := by
      intro z hz
      refine ((hf z).hasDerivAt.mul (hL z hz).neg.cexp).congr_deriv ?_
      have := hne z hz
      field_simp; ring
    have hconst : ∀ z ∈ RHP, f z * Complex.exp (-(G z + c)) = 1 := by
      intro z hz
      have h2 := isOpen_RHP.is_const_of_deriv_eq_zero convex_RHP.isPreconnected
        (f := fun z => f z * Complex.exp (-(G z + c)))
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz h1
      refine h2.trans ?_
      have : G 1 + c = Complex.log (f 1) := by rw [hc]; ring
      show f 1 * Complex.exp (-(G 1 + c)) = 1
      rw [this, Complex.exp_neg, Complex.exp_log (hne 1 h1), mul_inv_cancel₀ (hne 1 h1)]
    intro z hz
    have h3 := hconst z hz
    rw [Complex.exp_neg] at h3
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h3 |>.symm
  · intro x hx
    rw [← hval x hx]
    have hmem : ∀ y : ℝ, 0 < y → (y : ℂ) ∈ RHP := fun y hy => by show 0 < (y : ℂ).re; simpa using hy
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => G y + c - Complex.log (f y)) 0 y := by
      intro y hy
      obtain ⟨r, hr0, hry⟩ := hr y hy
      have h2 : f y ∈ Complex.slitPlane := by rw [hry]; exact Complex.ofReal_mem_slitPlane.2 hr0
      have h3 := ((hL y (hmem y hy)).sub ((hf y).hasDerivAt.clog h2)).comp_ofReal
      simpa using h3
    have h2 := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun y : ℝ => G y + c - Complex.log (f y)) (f' := fun _ => 0)
      (fun y hy => (hd y hy).hasDerivWithinAt) (fun y _ => by simp)
      (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hx)
    rw [zero_mul] at h2
    replace h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
    have h3 : G x + c - Complex.log (f x) = 0 := by
      refine h2.trans ?_
      show G ((1 : ℝ) : ℂ) + c - Complex.log (f ((1 : ℝ) : ℂ)) = 0
      rw [Complex.ofReal_one, hc]; ring
    exact sub_eq_zero.1 h3

/-- The chosen logarithm. It depends only on the function `f`. -/
noncomputable def hlog (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if h : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L RHP ∧ (∀ z ∈ RHP, Complex.exp (L z) = f z) ∧
      ∀ x : ℝ, 0 < x → L x = (Real.log ‖f x‖ : ℂ) then h.choose else 0

theorem hlog_spec {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∀ z ∈ RHP, f z ≠ 0)
    (hr : ∀ x : ℝ, 0 < x → ∃ r : ℝ, 0 < r ∧ f x = r) :
    DifferentiableOn ℂ (hlog f) RHP ∧ (∀ z ∈ RHP, Complex.exp (hlog f z) = f z) ∧
      ∀ x : ℝ, 0 < x → hlog f x = (Real.log ‖f x‖ : ℂ) := by
  have h := exists_log hf hne hr
  unfold hlog
  rw [dif_pos h]
  exact h.choose_spec

/-- Pointwise convergence of functions with Lipschitz constant 1 is uniform on intervals. -/
theorem unif_of_lip {ι : Type*} {l : Filter ι} {u : ι → ℝ → ℝ} {c : ℝ → ℝ}
    (hlip : ∀ n x y, 0 < x → 0 < y → |u n x - u n y| ≤ |x - y|)
    (hlim : ∀ x, 0 < x → Tendsto (fun n => u n x) l (𝓝 (c x))) {a X ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ x ∈ Icc a X, |u n x - c x| ≤ ε := by
  by_cases hne : l.NeBot
  swap
  · rw [not_neBot] at hne; subst hne; simp
  have hc : ∀ x y, 0 < x → 0 < y → |c x - c y| ≤ |x - y| := fun x y hx hy =>
    le_of_tendsto (((hlim x hx).sub (hlim y hy)).abs) (Eventually.of_forall fun n => hlip n x y hx hy)
  obtain ⟨t, htK, htf, hcov⟩ := (isCompact_Icc (a := a) (b := X)).finite_cover_balls (show 0 < ε / 3 by positivity)
  have h1 : ∀ᶠ n in l, ∀ y ∈ t, |u n y - c y| < ε / 3 := by
    rw [eventually_all_finite htf]
    intro y hy
    have := (hlim y (ha.trans_le (htK hy).1))
    have h2 := Metric.tendsto_nhds.1 this (ε / 3) (by positivity)
    simpa [Real.dist_eq] using h2
  filter_upwards [h1] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  rw [Metric.mem_ball, Real.dist_eq] at hxy
  have hx0 := ha.trans_le hx.1
  have hy0 := ha.trans_le (htK hy).1
  have e1 := abs_le.1 (hlip n x y hx0 hy0)
  have e2 := abs_le.1 (hc x y hx0 hy0)
  have e3 := abs_lt.1 (hn y hy)
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, hxy]

/-- **Convergence on the half-plane** from convergence on the positive axis. -/
theorem vitali_RHP {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℂ → ℂ} {r : ι → ℝ → ℝ}
    (hd : ∀ n, DifferentiableOn ℂ (u n) RHP) {B : ℝ} (hB : 0 ≤ B) (hre : ∀ n, ∀ z ∈ RHP, (u n z).re ≤ ‖z‖ + B)
    (hr : ∀ n (x : ℝ), 0 < x → u n x = r n x) (hr0 : ∀ n x, 0 < x → 0 ≤ r n x)
    (hlip : ∀ n x y, 0 < x → 0 < y → |r n x - r n y| ≤ |x - y|)
    (hlim : ∀ x, 0 < x → ∃ c, Tendsto (fun n => r n x) l (𝓝 c)) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p RHP ∧ TendstoLocallyUniformlyOn u p l RHP := by
  choose! c hc using hlim
  -- uniform bounds
  have hbd : ∀ C : Set ℂ, IsCompact C → C ⊆ RHP → ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ z ∈ C, ‖u n z‖ ≤ M := by
    intro C hC hCU
    obtain ⟨R, δ, hδ, hδR, _, hRC⟩ := big_disc hC hCU
    have hR0 : 0 < R := hδ.trans hδR
    have hM : 0 < 2 * R + B := by positivity
    refine ⟨2 * (2 * R + B) * R / (δ / 2) + (2 * R + B) * (2 * R) / (δ / 2), by positivity, fun n z hz => ?_⟩
    have hmem : ∀ w ∈ Metric.ball (0 : ℂ) (R - δ / 2), (R : ℂ) + w ∈ RHP := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      have := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)).1
      show 0 < ((R : ℂ) + w).re
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    have hF : DifferentiableOn ℂ (fun w => u n (R + w)) (Metric.ball 0 (R - δ / 2)) :=
      (hd n).comp (by fun_prop) hmem
    have hmaps : MapsTo (fun w => u n (R + w)) (Metric.ball 0 (R - δ / 2)) {z | z.re ≤ 2 * R + B} := by
      intro w hw
      have h1 := hre n _ (hmem w hw)
      rw [mem_ball_zero_iff] at hw
      have h2 : ‖(R : ℂ) + w‖ ≤ R + ‖w‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
      show (u n (R + w)).re ≤ _
      linarith
    have hzR := hRC z hz
    have h1 := Complex.borelCaratheodory hM hF hmaps (by linarith) (z := z - R) (by
      rw [mem_ball_zero_iff]; linarith)
    have h2 : ‖u n R‖ ≤ 2 * R + B := by
      have h3 := hre n R (by show 0 < (R : ℂ).re; simpa using hR0)
      rw [hr n R hR0, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hR0.le] at h3
      rw [hr n R hR0, Complex.norm_real, Real.norm_of_nonneg (hr0 n R hR0)]
      linarith
    simp only [add_sub_cancel, add_zero] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      exact mul_le_mul h2 (by linarith) (by linarith [norm_nonneg (z - (R : ℂ))]) hM.le
  -- uniform Cauchy property on compact sets
  have hcau : ∀ C : Set ℂ, IsCompact C → C ⊆ RHP → UniformCauchySeqOn u l C := by
    intro C hC hCU
    obtain ⟨X, hX, C', hC', hCU', θ, hθ, hsp⟩ := spread hC hCU one_pos
    obtain ⟨M, hM, hMb⟩ := hbd C' hC' hCU'
    intro V hV
    obtain ⟨η, hη, hηV⟩ := Metric.mem_uniformity_dist.1 hV
    -- choose the smallness on the real interval
    have h2M : 0 < 2 * M := by positivity
    have hlim0 : Tendsto (fun ε : ℝ => ε ^ θ * (2 * M)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε ^ θ * (2 * M)) (𝓝 0) (𝓝 ((0 : ℝ) ^ θ * (2 * M))) :=
        ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto).mul_const _
      rw [Real.zero_rpow hθ.ne', zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, ε ^ θ * (2 * M) < η ∧ 0 < ε ∧ ε ≤ 1 := by
      have hm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
      obtain ⟨ε, h1, h2⟩ := ((hlim0.eventually_lt_const hη).and hm).exists
      exact ⟨ε, h1, h2.1, h2.2⟩
    have hu := unif_of_lip hlip hc (X := X) one_pos (show 0 < ε * M by positivity)
    filter_upwards [hu.prod_mk hu] with q hq z hz
    refine hηV ?_
    rw [dist_eq_norm]
    refine (hsp (fun z => u q.1 z - u q.2 z) ((hd _).sub (hd _)) (2 * M) ε h2M hε2 hε3 (fun z hz => ?_)
      (fun x hx1 hx2 => ?_) z hz).trans_lt hε1
    · refine (norm_sub_le _ _).trans ?_
      have := hMb q.1 z hz; have := hMb q.2 z hz; linarith
    · have hx0 : 0 < x := by linarith
      show ‖u q.1 x - u q.2 x‖ ≤ _
      rw [hr _ x hx0, hr _ x hx0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have e1 := abs_le.1 (hq.1 x ⟨hx1, hx2⟩)
      have e2 := abs_le.1 (hq.2 x ⟨hx1, hx2⟩)
      rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hpt : ∀ z ∈ RHP, ∃ a, Tendsto (fun n => u n z) l (𝓝 a) := by
    intro z hz
    have h1 := hcau {z} isCompact_singleton (by simpa using hz)
    exact cauchy_map_iff_exists_tendsto.1 (h1.cauchy_map (mem_singleton z))
  choose! p hp using hpt
  have hloc : TendstoLocallyUniformlyOn u p l RHP := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_RHP]
    intro K hKU hK
    exact (hcau K hK hKU).tendstoUniformlyOn_of_tendsto fun z hz => hp z (hKU hz)
  exact ⟨p, hloc.differentiableOn (Eventually.of_forall hd) isOpen_RHP, hloc⟩

end LeeYang
