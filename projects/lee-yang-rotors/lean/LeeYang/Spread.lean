import Mathlib

/-! Interpolation: a bounded holomorphic function on the right half-plane that is small on a real
interval is small on every compact set. The proof uses Hadamard's three-lines theorem in elliptic
coordinates. -/

open Set Filter Topology Complex

namespace LeeYang

/-- The open right half-plane. -/
def RHP : Set ℂ := {z | 0 < z.re}

theorem isOpen_RHP : IsOpen RHP := isOpen_lt continuous_const Complex.continuous_re

theorem cosh_re_im (s : ℂ) : (Complex.cosh s).re = Real.cosh s.re * Real.cos s.im ∧
    (Complex.cosh s).im = Real.sinh s.re * Real.sin s.im := by
  have h : Complex.cosh s = ((Real.cosh s.re * Real.cos s.im : ℝ) : ℂ) +
      ((Real.sinh s.re * Real.sin s.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im s]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  constructor <;> rw [h] <;> simp [-Complex.ofReal_mul]

/-- Points of small imaginary part lie in the ellipse. -/
theorem ellipse_cover {w : ℂ} {ρ a : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) (hre : |w.re| ≤ ρ)
    (him : |w.im| ≤ Real.sqrt (1 - ρ ^ 2) * Real.sinh a) :
    ∃ s : ℂ, 0 ≤ s.re ∧ s.re ≤ a ∧ Complex.cosh s = w := by
  obtain ⟨s, hs, hw⟩ : ∃ s : ℂ, 0 ≤ s.re ∧ Complex.cosh s = w := by
    obtain ⟨t, ht⟩ := Complex.cos_surjective w
    have h1 : Complex.cosh (t * I) = w := by rw [Complex.cosh_mul_I, ht]
    rcases le_total 0 (t * I).re with h | h
    · exact ⟨_, h, h1⟩
    · exact ⟨-(t * I), by simpa using h, by rw [Complex.cosh_neg, h1]⟩
  refine ⟨s, hs, ?_, hw⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := cosh_re_im s
  rw [hw] at h1 h2
  have h3 : Real.cos s.im ^ 2 ≤ ρ ^ 2 := by
    have h4 : |Real.cos s.im| ≤ ρ := by
      rw [h1, abs_mul, abs_of_pos (Real.cosh_pos _)] at hre
      exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_cosh _)).trans hre
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h5 : Real.sqrt (1 - ρ ^ 2) ≤ |Real.sin s.im| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_add_cos_sq s.im])
  have h6 : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h7 : Real.sinh a < Real.sinh s.re := Real.sinh_lt_sinh.2 hcon
  have h8 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.2 ha
  rw [h2, abs_mul, abs_of_nonneg (h8.trans h7.le)] at him
  have h9 := mul_le_mul_of_nonneg_left h5 (h8.trans h7.le)
  nlinarith

/-- Real points of the ellipse left of the right focus. -/
theorem ellipse_real {x a : ℝ} (ha : 0 ≤ a) (h1 : -Real.cosh a ≤ x) (h2 : x ≤ 1) :
    ∃ s : ℂ, 0 ≤ s.re ∧ s.re ≤ a ∧ Complex.cosh s = x := by
  rcases le_total (-1) x with h | h
  · refine ⟨Real.arccos x * I, by simp, by simpa using ha, ?_⟩
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_arccos h h2]
  · obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, 0 ≤ b ∧ Real.cosh b = -x :=
      ⟨Real.arcosh (-x), Real.arcosh_nonneg (by linarith), Real.cosh_arcosh (by linarith)⟩
    have hba : b ≤ a := by
      have h3 : Real.cosh b ≤ Real.cosh a := by linarith
      have := Real.cosh_le_cosh.1 h3
      rwa [abs_of_nonneg hb, abs_of_nonneg ha] at this
    refine ⟨b + Real.pi * I, by simpa using hb, by simpa using hba, ?_⟩
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi,
      ← Complex.ofReal_cosh, hb2]
    push_cast; ring

/-- Three lines in elliptic coordinates. -/
theorem three_ellipse {u φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hu : DifferentiableOn ℂ u U)
    (hφ : Differentiable ℂ φ) {L : ℝ} (hL : 0 < L)
    (hmap : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ L → φ (Complex.cosh s) ∈ U) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hb : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ L → ‖u (φ (Complex.cosh s))‖ ≤ M)
    (hs : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → ‖u (φ x)‖ ≤ ε * M) {a : ℝ} (haL : a < L) {s : ℂ}
    (hs0 : 0 ≤ s.re) (hsa : s.re ≤ a) : ‖u (φ (Complex.cosh s))‖ ≤ ε ^ (1 - a / L) * M := by
  set g : ℂ → ℂ := fun t => u (φ (Complex.cosh (L * t))) with hg
  have hre : ∀ t : ℂ, ((L : ℂ) * t).re = L * t.re := fun t => by simp
  have hmem : ∀ t : ℂ, t ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 →
      0 ≤ ((L : ℂ) * t).re ∧ ((L : ℂ) * t).re ≤ L := by
    intro t ht
    rw [hre]
    exact ⟨mul_nonneg hL.le ht.1, mul_le_of_le_one_right hL.le ht.2⟩
  have hd : ∀ t : ℂ, t ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 → DifferentiableAt ℂ g t := by
    intro t ht
    have h1 := hu.differentiableAt (hU.mem_nhds (hmap _ (hmem t ht).1 (hmem t ht).2))
    have h2 : DifferentiableAt ℂ (fun t : ℂ => φ (Complex.cosh (L * t))) t :=
      (hφ _).comp t (by fun_prop)
    exact h1.comp t h2
  have hdc : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    refine ⟨fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt, fun t ht => ?_⟩
    have h1 : t ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
      have h2 : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆
          Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
        closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)
      exact h2 ht
    exact (hd t h1).continuousAt.continuousWithinAt
  have hbdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hb _ (hmem t ht).1 (hmem t ht).2
  have hz : s / L ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    show (s / L).re ∈ Icc (0 : ℝ) 1
    rw [Complex.div_ofReal_re]
    exact ⟨div_nonneg hs0 hL.le, (div_le_one hL).2 (hsa.trans haL.le)⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' g hz hdc hbdd
    (a := ε * M) (b := M) (fun t ht => by
      have ht0 : t.re = 0 := ht
      have h4 : (L : ℂ) * t = ((L * t.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [ht0]
      show ‖u (φ (Complex.cosh (L * t)))‖ ≤ _
      rw [h4, Complex.cosh_mul_I, ← Complex.ofReal_cos]
      exact hs _ (Real.neg_one_le_cos _) (Real.cos_le_one _))
    (fun t ht => by
      have ht1 : t.re = 1 := ht
      exact hb _ (hmem t (by show t.re ∈ Icc (0 : ℝ) 1; rw [ht1]; simp)).1
        (hmem t (by show t.re ∈ Icc (0 : ℝ) 1; rw [ht1]; simp)).2)
  have h5 : g (s / L) = u (φ (Complex.cosh s)) := by
    simp only [hg]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hL.ne')]
  rw [h5, Complex.div_ofReal_re] at h3
  refine h3.trans ?_
  rw [Real.mul_rpow hε.le hM.le, mul_assoc, ← Real.rpow_add hM]
  have h6 : 1 - s.re / L + s.re / L = 1 := by ring
  rw [h6, Real.rpow_one]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_) hM.le
  have := div_le_div_of_nonneg_right hsa hL.le
  linarith

/-- From a real interval to a larger real interval. -/
theorem spread_real {δ h₀ X : ℝ} (hδ : 0 < δ) (h1 : δ < h₀) (h2 : h₀ < X) :
    ∃ C' : Set ℂ, IsCompact C' ∧ C' ⊆ RHP ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ u : ℂ → ℂ, DifferentiableOn ℂ u RHP →
      ∀ M ε : ℝ, 0 < M → 0 < ε → ε ≤ 1 → (∀ z ∈ C', ‖u z‖ ≤ M) →
      (∀ x : ℝ, h₀ ≤ x → x ≤ X → ‖u x‖ ≤ ε * M) →
      ∀ x : ℝ, δ ≤ x → x ≤ X → ‖u x‖ ≤ ε ^ θ * M := by
  set c := (h₀ + X) / 2 with hc
  set r := (X - h₀) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have g1 : 1 ≤ (c - δ) / r := by rw [le_div_iff₀ hr0]; rw [hc, hr]; linarith
  have g2 : (c - δ) / r < (c - δ / 2) / r := div_lt_div_of_pos_right (by linarith) hr0
  set a := Real.arcosh ((c - δ) / r) with ha
  set L := Real.arcosh ((c - δ / 2) / r) with hL
  have ha0 : 0 ≤ a := Real.arcosh_nonneg g1
  have ca : Real.cosh a = (c - δ) / r := Real.cosh_arcosh g1
  have cL : Real.cosh L = (c - δ / 2) / r := Real.cosh_arcosh (g1.trans g2.le)
  have hL0' : 0 ≤ L := Real.arcosh_nonneg (g1.trans g2.le)
  have haL : a < L := by
    have : Real.cosh a < Real.cosh L := by rw [ca, cL]; exact g2
    have := Real.cosh_lt_cosh.1 this
    rwa [abs_of_nonneg ha0, abs_of_nonneg hL0'] at this
  have hL0 : 0 < L := ha0.trans_lt haL
  let φ : ℂ → ℂ := fun w => c + r * w
  have key : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ L → δ / 2 ≤ (φ (Complex.cosh s)).re ∧
      ‖φ (Complex.cosh s)‖ ≤ |c| + r * (Real.cosh L + Real.cosh L) := by
    intro s hs hsL
    obtain ⟨e1, e2⟩ := cosh_re_im s
    have h3 : Real.cosh s.re ≤ Real.cosh L := Real.cosh_le_cosh.2 (by
      rwa [abs_of_nonneg hs, abs_of_nonneg hL0'])
    have h4 : |(Complex.cosh s).re| ≤ Real.cosh L := by
      rw [e1, abs_mul, abs_of_pos (Real.cosh_pos _)]
      exact (mul_le_of_le_one_right (Real.cosh_pos _).le (Real.abs_cos_le_one _)).trans h3
    have h5 : |(Complex.cosh s).im| ≤ Real.cosh L := by
      rw [e2, abs_mul, abs_of_nonneg (Real.sinh_nonneg_iff.2 hs)]
      exact (mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 hs) (Real.abs_sin_le_one _)).trans
        ((Real.sinh_lt_cosh _).le.trans h3)
    constructor
    · show δ / 2 ≤ ((c : ℂ) + r * Complex.cosh s).re
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      have h6 := (abs_le.1 h4).1
      have h7 := mul_le_mul_of_nonneg_left h6 hr0.le
      have h8 : r * Real.cosh L = c - δ / 2 := by rw [cL]; field_simp
      linarith
    · show ‖(c : ℂ) + r * Complex.cosh s‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h4 h5)) hr0.le
  refine ⟨{z | δ / 2 ≤ z.re} ∩ Metric.closedBall 0 (|c| + r * (Real.cosh L + Real.cosh L)),
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_re),
    fun z hz => (half_pos hδ).trans_le hz.1, 1 - a / L, by rw [sub_pos, div_lt_one hL0]; exact haL,
    fun u hu M ε hM hε hε1 hb hs x hx1 hx2 => ?_⟩
  have hin : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ L → φ (Complex.cosh s) ∈ {z | δ / 2 ≤ z.re} ∩
      Metric.closedBall 0 (|c| + r * (Real.cosh L + Real.cosh L)) := fun s h3 h4 =>
    ⟨(key s h3 h4).1, by simpa using (key s h3 h4).2⟩
  obtain ⟨s, hs0, hsa, hsx⟩ := ellipse_real (x := (x - c) / r) ha0
    (by rw [ca, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hr0.le)
    (by rw [div_le_one hr0, hc, hr]; linarith)
  have h3 := three_ellipse isOpen_RHP hu (φ := φ) (by fun_prop) hL0
    (fun s h3 h4 => (half_pos hδ).trans_le (key s h3 h4).1) hM hε hε1
    (fun s h3 h4 => hb _ (hin s h3 h4)) (fun y hy1 hy2 => by
      have h4 : φ y = ((c + r * y : ℝ) : ℂ) := by simp [φ]
      rw [h4]
      exact hs _ (by rw [hc, hr]; nlinarith) (by rw [hc, hr]; nlinarith)) haL hs0 hsa
  have h4 : φ (Complex.cosh s) = x := by
    rw [hsx]; simp only [φ]; rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; field_simp; ring
  rwa [h4] at h3

/-- From a large real interval to a compact set. -/
theorem spread_compact {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ RHP) :
    ∃ A : ℝ, 0 < A ∧ ∃ C' : Set ℂ, IsCompact C' ∧ C' ⊆ RHP ∧ ∃ θ : ℝ, 0 < θ ∧
      ∀ u : ℂ → ℂ, DifferentiableOn ℂ u RHP → ∀ M ε : ℝ, 0 < M → 0 < ε → ε ≤ 1 → (∀ z ∈ C', ‖u z‖ ≤ M) →
      (∀ x : ℝ, Real.exp (-A) ≤ x → x ≤ Real.exp A → ‖u x‖ ≤ ε * M) → ∀ z ∈ C, ‖u z‖ ≤ ε ^ θ * M := by
  have hslit : ∀ z ∈ C, z ∈ Complex.slitPlane := fun z hz => Or.inl (hCU hz)
  have hlog : ContinuousOn Complex.log C := fun z hz =>
    (continuousAt_clog (hslit z hz)).continuousWithinAt
  -- bounds for the logarithm on `C`
  obtain ⟨η₀, hη0, hη1, hη⟩ : ∃ η₀ : ℝ, 0 ≤ η₀ ∧ η₀ < Real.pi / 2 ∧ ∀ z ∈ C, |(Complex.log z).im| ≤ η₀ := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, by positivity, by simp⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hC.exists_isMaxOn hne
        ((continuous_abs.comp Complex.continuous_im).comp_continuousOn hlog)
      refine ⟨|(Complex.log z₀).im|, abs_nonneg _, ?_, fun z hz => hmax hz⟩
      rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hCU hz₀))
  obtain ⟨R₀, hR⟩ := hC.exists_bound_of_continuousOn (Complex.continuous_re.comp_continuousOn hlog)
  set R := max R₀ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRC : ∀ z ∈ C, |(Complex.log z).re| ≤ R := fun z hz => (hR z hz).trans (le_max_left _ _)
  set η₁ := (η₀ + Real.pi / 2) / 2 with hη₁
  have h01 : η₀ < η₁ := by rw [hη₁]; linarith
  have h1p : η₁ < Real.pi / 2 := by rw [hη₁]; linarith
  have hη₁0 : 0 < η₁ := hη0.trans_lt h01
  -- a large parameter
  obtain ⟨A, hAR, hA⟩ : ∃ A : ℝ, R < A ∧ η₀ < η₁ * Real.sqrt (1 - (R / A) ^ 2) := by
    have h1 : Tendsto (fun A : ℝ => η₁ * Real.sqrt (1 - (R / A) ^ 2)) atTop (𝓝 (η₁ * Real.sqrt (1 - 0 ^ 2))) :=
      (((Real.continuous_sqrt.tendsto _).comp (((tendsto_const_nhds.div_atTop tendsto_id).pow 2).const_sub 1))).const_mul _
    have h2 : η₀ < η₁ * Real.sqrt (1 - 0 ^ 2) := by simpa using h01
    obtain ⟨A, h3, h4⟩ := ((eventually_gt_atTop R).and (h1.eventually_const_lt h2)).exists
    exact ⟨A, h3, h4⟩
  have hA0 : 0 < A := by linarith
  set ρ := R / A with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one hA0).2 hAR
  have hsq : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set a := Real.arsinh (η₀ / (A * Real.sqrt (1 - ρ ^ 2))) with ha
  set L := Real.arsinh (η₁ / A) with hL
  have ha0 : 0 ≤ a := Real.arsinh_nonneg_iff.2 (by positivity)
  have haL : a < L := by
    refine Real.arsinh_lt_arsinh.2 ?_
    rw [div_lt_div_iff₀ (by positivity) hA0]
    nlinarith
  have hL0 : 0 < L := ha0.trans_lt haL
  have sL : Real.sinh L = η₁ / A := Real.sinh_arsinh _
  let φ : ℂ → ℂ := fun w => Complex.exp (A * w)
  set B := A * Real.cosh L with hB
  have key : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ L → ((A : ℂ) * Complex.cosh s) ∈ Icc (-B) B ×ℂ Icc (-η₁) η₁ := by
    intro s hs hsL
    obtain ⟨e1, e2⟩ := cosh_re_im s
    have h3 : Real.cosh s.re ≤ Real.cosh L := Real.cosh_le_cosh.2 (by
      rwa [abs_of_nonneg hs, abs_of_nonneg hL0.le])
    have h4 : |(Complex.cosh s).re| ≤ Real.cosh L := by
      rw [e1, abs_mul, abs_of_pos (Real.cosh_pos _)]
      exact (mul_le_of_le_one_right (Real.cosh_pos _).le (Real.abs_cos_le_one _)).trans h3
    have h5 : |(Complex.cosh s).im| ≤ Real.sinh L := by
      rw [e2, abs_mul, abs_of_nonneg (Real.sinh_nonneg_iff.2 hs)]
      exact (mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 hs) (Real.abs_sin_le_one _)).trans
        (Real.sinh_le_sinh.2 hsL)
    rw [Complex.mem_reProdIm, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    constructor
    · have h6 := abs_le.1 h4
      exact ⟨by rw [hB]; nlinarith [h6.1], by rw [hB]; exact mul_le_mul_of_nonneg_left h6.2 hA0.le⟩
    · have h6 := abs_le.1 h5
      have h7 : A * Real.sinh L = η₁ := by rw [sL]; field_simp
      exact ⟨by rw [← h7]; nlinarith [h6.1], by rw [← h7]; exact mul_le_mul_of_nonneg_left h6.2 hA0.le⟩
  set K : Set ℂ := Complex.exp '' (Icc (-B) B ×ℂ Icc (-η₁) η₁) with hK
  have hKU : K ⊆ RHP := by
    rintro _ ⟨q, hq, rfl⟩
    show 0 < (Complex.exp q).re
    rw [Complex.exp_re]
    have := hq.2
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [this.1], by linarith [this.2]⟩)
  refine ⟨A, hA0, K, (isCompact_Icc.reProdIm isCompact_Icc).image Complex.continuous_exp, hKU, 1 - a / L,
    by rw [sub_pos, div_lt_one hL0]; exact haL, fun u hu M ε hM hε hε1 hb hs z hz => ?_⟩
  obtain ⟨s, hs0, hsa, hsx⟩ := ellipse_cover (w := Complex.log z / A) hρ0 hρ1 ha0
    (by rw [Complex.div_ofReal_re, abs_div, abs_of_pos hA0, hρ]
        exact div_le_div_of_nonneg_right (hRC z hz) hA0.le)
    (by rw [Complex.div_ofReal_im, abs_div, abs_of_pos hA0, ha, Real.sinh_arsinh]
        have : Real.sqrt (1 - ρ ^ 2) * (η₀ / (A * Real.sqrt (1 - ρ ^ 2))) = η₀ / A := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_right (hη z hz) hA0.le)
  have h3 := three_ellipse isOpen_RHP hu (φ := φ) (by fun_prop) hL0
    (fun s h3 h4 => hKU ⟨_, key s h3 h4, rfl⟩) hM hε hε1
    (fun s h3 h4 => hb _ ⟨_, key s h3 h4, rfl⟩) (fun y hy1 hy2 => by
      have h4 : φ y = ((Real.exp (A * y) : ℝ) : ℂ) := by simp [φ]
      rw [h4]
      exact hs _ (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_le_exp.2 (by nlinarith))) haL hs0 hsa
  have h4 : φ (Complex.cosh s) = z := by
    rw [hsx]; simp only [φ]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hA0.ne'), Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
  rwa [h4] at h3

/-- **Interpolation.** -/
theorem spread {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ RHP) {h₀ : ℝ} (hh : 0 < h₀) :
    ∃ X : ℝ, h₀ < X ∧ ∃ C' : Set ℂ, IsCompact C' ∧ C' ⊆ RHP ∧ ∃ θ : ℝ, 0 < θ ∧
      ∀ u : ℂ → ℂ, DifferentiableOn ℂ u RHP → ∀ M ε : ℝ, 0 < M → 0 < ε → ε ≤ 1 → (∀ z ∈ C', ‖u z‖ ≤ M) →
      (∀ x : ℝ, h₀ ≤ x → x ≤ X → ‖u x‖ ≤ ε * M) → ∀ z ∈ C, ‖u z‖ ≤ ε ^ θ * M := by
  obtain ⟨A, hA, C₂, hC₂, hU₂, θ₂, hθ₂, H₂⟩ := spread_compact hC hCU
  have hδ : 0 < min (Real.exp (-A)) (h₀ / 2) := lt_min (Real.exp_pos _) (by linarith)
  have hX : h₀ < max (Real.exp A) (h₀ + 1) := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨C₁, hC₁, hU₁, θ₁, hθ₁, H₁⟩ := spread_real hδ ((min_le_right _ _).trans_lt (by linarith)) hX
  refine ⟨_, hX, C₁ ∪ C₂, hC₁.union hC₂, union_subset hU₁ hU₂, θ₁ * θ₂, mul_pos hθ₁ hθ₂,
    fun u hu M ε hM hε hε1 hb hs z hz => ?_⟩
  have h1 := H₁ u hu M ε hM hε hε1 (fun z hz => hb z (Or.inl hz)) hs
  have h2 := H₂ u hu M (ε ^ θ₁) hM (Real.rpow_pos_of_pos hε _) (Real.rpow_le_one hε.le hε1 hθ₁.le)
    (fun z hz => hb z (Or.inr hz))
    (fun x hx1 hx2 => h1 x ((min_le_left _ _).trans hx1) (hx2.trans (le_max_left _ _))) z hz
  rwa [← Real.rpow_mul hε.le] at h2

/-- A disc in the half-plane that contains a given compact set. -/
theorem big_disc {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ RHP) :
    ∃ R δ : ℝ, 0 < δ ∧ δ < R ∧ 1 ≤ R ∧ ∀ z ∈ C, ‖z - R‖ ≤ R - δ := by
  obtain ⟨a, ha, haC⟩ : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ C, a ≤ z.re := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hC.exists_isMinOn hne Complex.continuous_re.continuousOn
      exact ⟨z₀.re, hCU hz₀, fun z hz => hmin hz⟩
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn continuousOn_id
  set R := max (max (B ^ 2 / a) a) 1 with hR
  have hRa : a ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRB : B ^ 2 ≤ R * a := by
    rw [← div_le_iff₀ ha]; exact (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R, a / 2, half_pos ha, by linarith, le_max_right _ _, fun z hz => ?_⟩
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  have h1 : ‖z - R‖ ^ 2 = ‖z‖ ^ 2 - 2 * R * z.re + R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h2 : ‖z‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB z hz) 2
  have h3 := mul_le_mul_of_nonneg_left (haC z hz) (ha.le.trans hRa)
  rw [h1]; nlinarith [sq_nonneg a]

end LeeYang
