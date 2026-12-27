import C01.Step
set_option linter.all false

/-! # The invariants of a stage -/

open Filter Topology Set MeasureTheory
open scoped unitInterval NNReal

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-- A strongly continuous semigroup of unital contractions on the functions on `K`, interpolated over the
gaps of `K`. The point `o` is absorbing. -/
structure Stage (K : Set I) (o : I) (S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)) : Prop where
  cont : ∀ h, Continuous fun t => S t h
  contr : ∀ t h, ‖S t h‖ ≤ ‖h‖
  unital : ∀ t, S t 1 = 1
  dep : ∀ t (h h' : C(I, 𝕜)), EqOn h h' K → S t h = S t h'
  init : ∀ h : C(I, 𝕜), EqOn (S 0 h) h K
  semi : ∀ s t h, S s (S t h) = S (s + t) h
  mem : o ∈ K
  fix : ∀ t h, S t h o = h o
  aff : ∀ a b, IsGap K a b → ∀ t h, Aff (S t h) a b

/-- `S'` comes from `S` when `y` is added, with the jump rate `λ` to the two endpoints. -/
def IsStep (S S' : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)) (l r y o : I) (lam : ℝ) : Prop :=
  ∀ (t : ℝ≥0) h, S' t h = S t h + (vv S y o lam t h - S t h y) • tent 𝕜 l r y

section Step

variable {K : Set I} {o : I} {S S' : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (H : Stage K o S) {l r y : I} (hg : IsGap K l r)
  (hy : (y : ℝ) = ((l : ℝ) + r) / 2) {lam : ℝ} (hl : 0 ≤ lam)
include H hl

lemma Stage.orbit_le (h : C(I, 𝕜)) (s : ℝ≥0) (x : I) : ‖S s h x‖ ≤ ‖h‖ :=
  ((S s h).norm_coe_le_norm x).trans (H.contr s h)

lemma norm_vv_le {t : ℝ} (ht : 0 ≤ t) (h : C(I, 𝕜)) : ‖vv S y o lam t h‖ ≤ ‖h‖ := by
  have h1 := vv_bound H.cont y o hl ht h 0 (b := ‖h‖) (W := fun _ => (1 + lam) * ‖h‖)
    (Φ := fun s => Real.exp ((1 + lam) * s) * ‖h‖) continuous_const (fun s => by
      have := (((hasDerivAt_id s).const_mul (1 + lam)).exp).mul_const ‖h‖
      simpa [mul_assoc] using this) (by simpa using h.norm_coe_le_norm y) (fun s _ _ => by
      rw [mul_zero, sub_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hl]
      have := mul_le_mul_of_nonneg_left (H.orbit_le hl h s.toNNReal y) hl
      linarith [h.norm_coe_le_norm o])
  rw [sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : Real.exp (-((1 + lam) * t)) * Real.exp ((1 + lam) * t) = 1 := by rw [← Real.exp_add]; simp
  simp only [mul_zero, Real.exp_zero, one_mul]
  linear_combination ‖h‖ * h2

lemma vv_one {t : ℝ} (ht : 0 ≤ t) : vv S y o lam t 1 = 1 := by
  have h1 := vv_bound H.cont y o hl ht 1 1 (b := 0) (W := fun _ => 0) (Φ := fun _ => 0) continuous_const
    (fun s => by simpa using hasDerivAt_const s (0 : ℝ)) (by simp) (fun s _ _ => by rw [H.unital]; simp [add_comm])
  simp only [sub_self, add_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The operators after a step exist. -/
lemma exists_step (l r y : I) : ∃ S' : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜), IsStep S S' l r y o lam := by
  let V : ℝ≥0 → StrongDual 𝕜 C(I, 𝕜) := fun t => LinearMap.mkContinuous
    { toFun := vv S y o lam t, map_add' := vv_add H.cont y o t, map_smul' := fun c h => vv_smul y o t c h } 1
    fun h => by rw [one_mul]; exact norm_vv_le H hl t.coe_nonneg h
  exact ⟨fun t => S t + (V t - (delta 𝕜 y).comp (S t)).smulRight (tent 𝕜 l r y), fun t h => rfl⟩

variable (hS : IsStep S S' l r y o lam)
include hS

omit H hl in
lemma step_apply (t : ℝ≥0) (h : C(I, 𝕜)) (x : I) :
    S' t h x = S t h x + (vv S y o lam t h - S t h y) * (tentR l r y x : 𝕜) := by rw [hS t h]; rfl

include hg hy

omit H hl in
/-- Nothing changes on `K`. -/
lemma step_eqOn (t : ℝ≥0) (h : C(I, 𝕜)) : EqOn (S' t h) (S t h) K := fun x hx => by
  have h1 : x ≤ l ∨ r ≤ x := by
    by_contra h2; push Not at h2; exact hg.2.2.2 x hx h2
  rw [step_apply hS, tentR_out hg.2.2.1 hy h1]; simp

omit H hl in
lemma step_y (t : ℝ≥0) (h : C(I, 𝕜)) : S' t h y = vv S y o lam t h := by
  rw [step_apply hS, tentR_mid hg.2.2.1 hy]; simp

omit hl in
/-- Each value after the step is a convex combination of a value before the step and the new value. -/
lemma step_conv (x : I) : ∃ z, (∀ g : I → 𝕜, Aff g l r →
      g x = ((1 - tentR l r y x : ℝ) : 𝕜) * g z + (tentR l r y x : 𝕜) * g y) ∧ ∀ (t : ℝ≥0) h,
    S' t h x = ((1 - tentR l r y x : ℝ) : 𝕜) * S t h z + (tentR l r y x : 𝕜) * vv S y o lam t h := by
  obtain ⟨z, hz⟩ := tent_conv (𝕜 := 𝕜) hg.2.2.1 hy x
  refine ⟨z, hz, fun t h => ?_⟩
  rw [step_apply hS, hz _ (H.aff l r hg t h)]; ring

omit H hl hS hg in
lemma conv_norm_le (hlr : l < r) (x : I) {p q : 𝕜} {C : ℝ} (hp : ‖p‖ ≤ C) (hq : ‖q‖ ≤ C) :
    ‖((1 - tentR l r y x : ℝ) : 𝕜) * p + (tentR l r y x : 𝕜) * q‖ ≤ C := by
  have h1 := tentR_nonneg hlr hy x; have h2 := tentR_le_one hlr hy x
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h2)]
  have h3 := mul_le_mul_of_nonneg_left hp (sub_nonneg.2 h2)
  have h4 := mul_le_mul_of_nonneg_left hq h1
  linarith

/-- The invariants pass to the next stage. -/
theorem Stage.step : Stage (insert y K) o S' := by
  have hdep : ∀ (t : ℝ) (h h' : C(I, 𝕜)), EqOn h h' (insert y K) → vv S y o lam t h = vv S y o lam t h' := fun t h h' he => by
    have h1 := H.dep
    rw [vv, vv, he (mem_insert _ _), he (mem_insert_of_mem _ H.mem)]
    simp only [fun s => h1 s h h' fun x hx => he (mem_insert_of_mem _ hx)]
  refine ⟨fun h => ?_, fun t h => ?_, fun t => ?_, fun t h h' he => ?_, fun h => ?_, fun s t h => ?_,
    mem_insert_of_mem _ H.mem, fun t h => ?_, fun a b hab t h => ?_⟩
  · simp only [hS _ h]
    exact (H.cont h).add ((((continuous_vv H.cont y o h).comp NNReal.continuous_coe).sub
      ((continuous_eval_const y).comp (H.cont h))).smul continuous_const)
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    obtain ⟨z, -, hz⟩ := step_conv H hg hy hS x
    rw [hz]
    exact conv_norm_le hy hg.2.2.1 x (H.orbit_le hl h t z) (norm_vv_le H hl t.coe_nonneg h)
  · rw [hS, H.unital, vv_one H hl t.coe_nonneg]; simp
  · rw [hS, hS, H.dep t h h' fun x hx => he (mem_insert_of_mem _ hx), hdep t h h' he]
  · rintro x (rfl | hx)
    · rw [step_y hg hy hS, NNReal.coe_zero, vv_zero]
    · rw [step_eqOn hg hy hS 0 h hx, H.init h hx]
  · have h1 : ∀ s, S s (S' t h) = S (s + t) h := fun s => by
      rw [H.dep s _ _ (step_eqOn hg hy hS t h), H.semi]
    rw [hS s, hS (s + t), h1]
    congr 2
    rw [NNReal.coe_add, vv_shift H.cont y o s.coe_nonneg t.coe_nonneg, vv, step_y hg hy hS, step_eqOn hg hy hS t h H.mem, H.fix]
    congr 2
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le s.coe_nonneg] at hr
    beta_reduce
    rw [h1, Real.toNNReal_add hr.1 t.coe_nonneg, Real.toNNReal_coe]
  · rw [step_eqOn hg hy hS t h H.mem, H.fix]
  · have h1 : ∀ c d, Aff (S t h) c d → Aff (tent 𝕜 l r y) c d → Aff (S' t h) c d := fun c d hc hd => by
      have := hc.add_smul hd (vv S y o lam t h - S t h y)
      rw [hS t h]; exact this
    have ho := H.aff l r hg t h
    rcases gap_cases hg hy hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hab', h2⟩
    · exact h1 _ _ (ho.sub_interval hg.2.2.1 le_rfl (l_lt_mid hg.2.2.1 hy).le (mid_lt_r hg.2.2.1 hy).le)
        (aff_tent_left hg.2.2.1 hy)
    · exact h1 _ _ (ho.sub_interval hg.2.2.1 (l_lt_mid hg.2.2.1 hy).le (mid_lt_r hg.2.2.1 hy).le le_rfl)
        (aff_tent_right hg.2.2.1 hy)
    · refine h1 _ _ (H.aff a b hab' t h) fun x hx1 hx2 => ?_
      have h3 : ∀ x, a ≤ x → x ≤ b → tent 𝕜 l r y x = 0 := fun x hx1 hx2 => by
        change (tentR l r y x : 𝕜) = 0
        rw [tentR_out hg.2.2.1 hy (h2.imp (fun h => hx2.trans h) fun h => h.trans hx1)]; simp
      rw [h3 x hx1 hx2, h3 a le_rfl hab'.2.2.1.le, h3 b hab'.2.2.1.le le_rfl]; ring

end Step

/-! ### Estimates for one step -/

section Estimates

variable {K : Set I} {o : I} {S S' : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (H : Stage K o S) {l r y : I} (hg : IsGap K l r)
  (hy : (y : ℝ) = ((l : ℝ) + r) / 2) {lam : ℝ} (hl : 0 ≤ lam) (hS : IsStep S S' l r y o lam)
include H hg hy hl hS

/-- A Lipschitz bound of the orbit of an interpolated function passes to the next stage. -/
lemma step_lipschitz {h : C(I, 𝕜)} {L : ℝ} (hL : 2 * ‖h‖ ≤ L) (h0 : S 0 h = h) (hb : ∀ t : ℝ≥0, ‖S t h - h‖ ≤ L * t) :
    S' 0 h = h ∧ ∀ t : ℝ≥0, ‖S' t h - h‖ ≤ L * t := by
  constructor
  · rw [hS, h0, NNReal.coe_zero, vv_zero]; simp
  intro t
  have hL0 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 2 * ‖h‖).trans hL
  have h1 : ‖vv S y o lam t h - h y‖ ≤ L * t := by
    have h2 := vv_bound H.cont y o hl t.coe_nonneg h (h y) (b := 0) (W := fun s => L * ((1 + lam) * s + 1))
      (Φ := fun s => L * (s * Real.exp ((1 + lam) * s))) (by fun_prop) (fun s => by
        have h3 := ((hasDerivAt_id s).mul (((hasDerivAt_id s).const_mul (1 + lam)).exp)).const_mul L
        exact h3.congr_deriv (by simp only [id]; ring)) (by simp) (fun s hs _ => by
        have h4 : (lam : 𝕜) * S s.toNNReal h y + h o - ((1 + lam : ℝ) : 𝕜) * h y =
            (lam : 𝕜) * (S s.toNNReal h y - h y) + (h o - h y) := by push_cast; ring
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hl]
        have h5 : ‖S s.toNNReal h y - h y‖ ≤ L * s := by
          have := ((S s.toNNReal h - h).norm_coe_le_norm y).trans (hb s.toNNReal)
          rwa [Real.coe_toNNReal s hs] at this
        have h6 : ‖h o - h y‖ ≤ L := (norm_sub_le _ _).trans (by linarith [h.norm_coe_le_norm o, h.norm_coe_le_norm y])
        have h7 := mul_le_mul_of_nonneg_left h5 hl
        nlinarith [mul_nonneg hL0 hs])
    refine h2.trans (le_of_eq ?_)
    have h3 : Real.exp (-((1 + lam) * t)) * Real.exp ((1 + lam) * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (L * t) * h3
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  obtain ⟨z, hz, hz'⟩ := step_conv H hg hy hS x
  have h2 := hz h (by have := H.aff l r hg 0 h; rwa [h0] at this)
  rw [ContinuousMap.sub_apply, hz', h2]
  have h3 := conv_norm_le (𝕜 := 𝕜) hy hg.2.2.1 x (((S t h - h).norm_coe_le_norm z).trans (hb t)) h1
  refine (le_of_eq ?_).trans h3
  congr 1
  rw [ContinuousMap.sub_apply]; ring

/-- The change at a step. -/
lemma step_change {h : C(I, 𝕜)} {L : ℝ} (hL : 2 * ‖h‖ ≤ L) (hb : ∀ t : ℝ≥0, ‖S t h - h‖ ≤ L * t)
    (t : ℝ≥0) : ‖S' t h - S t h‖ ≤ 2 * L / (1 + lam) := by
  have hL0 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 2 * ‖h‖).trans hL
  have ha : 0 < 1 + lam := by linarith
  have h1 : ‖vv S y o lam t h - S t h y‖ ≤ 2 * L / (1 + lam) := by
    have h2 := vv_bound H.cont y o hl t.coe_nonneg h (S t h y) (b := L * t) (W := fun s => L * ((1 + lam) * (t - s) + 1))
      (Φ := fun s => L * ((t - s) * Real.exp ((1 + lam) * s) + 2 / (1 + lam) * Real.exp ((1 + lam) * s))) (by fun_prop) (fun s => by
        have h3 := ((((hasDerivAt_id s).const_sub (t : ℝ)).mul (((hasDerivAt_id s).const_mul (1 + lam)).exp)).add
          ((((hasDerivAt_id s).const_mul (1 + lam)).exp).const_mul (2 / (1 + lam)))).const_mul L
        exact h3.congr_deriv (by simp only [id]; field_simp; ring)) (by
        rw [norm_sub_rev]; exact ((S t h - h).norm_coe_le_norm y).trans (hb t)) (fun s hs hst => by
        have h4 : (lam : 𝕜) * S s.toNNReal h y + h o - ((1 + lam : ℝ) : 𝕜) * S t h y =
            (lam : 𝕜) * (S s.toNNReal h y - S t h y) + (h o - S t h y) := by push_cast; ring
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hl]
        have h5 : ‖S s.toNNReal h y - S t h y‖ ≤ L * (t - s) := by
          have h6 : s.toNNReal + (t - s.toNNReal) = t := add_tsub_cancel_of_le (Real.toNNReal_le_iff_le_coe.2 hst)
          have h7 : S t h = S s.toNNReal (S (t - s.toNNReal) h) := by rw [H.semi, h6]
          have h8 : ((t - s.toNNReal : ℝ≥0) : ℝ) = t - s := by
            rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 hst), Real.coe_toNNReal s hs]
          rw [h7, ← ContinuousMap.sub_apply, ← map_sub, ← h8]
          refine ((ContinuousMap.norm_coe_le_norm _ y).trans (H.contr _ _)).trans ?_
          rw [norm_sub_rev]; exact hb _
        have h6 : ‖h o - S t h y‖ ≤ L := (norm_sub_le _ _).trans (by linarith [h.norm_coe_le_norm o, H.orbit_le hl h t y])
        have h7 := mul_le_mul_of_nonneg_left h5 hl
        nlinarith [mul_nonneg hL0 (sub_nonneg.2 hst)])
    refine h2.trans ?_
    have h3 : Real.exp (-((1 + lam) * t)) * Real.exp ((1 + lam) * t) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (-((1 + lam) * t)) * (L * t + (L * ((t - t) * Real.exp ((1 + lam) * t) + 2 / (1 + lam) * Real.exp ((1 + lam) * t)) -
        L * ((t - 0) * Real.exp ((1 + lam) * 0) + 2 / (1 + lam) * Real.exp ((1 + lam) * 0)))) =
        2 * L / (1 + lam) - 2 * L / (1 + lam) * Real.exp (-((1 + lam) * t)) := by
      rw [mul_zero, Real.exp_zero]
      linear_combination (2 * L / (1 + lam)) * h3
    rw [h4]
    have : 0 ≤ 2 * L / (1 + lam) * Real.exp (-((1 + lam) * t)) := by positivity
    linarith
  rw [hS, add_sub_cancel_left, norm_smul]
  have h2 : ‖tent 𝕜 l r y‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
    change ‖(tentR l r y x : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal, abs_of_nonneg (tentR_nonneg hg.2.2.1 hy x)]; exact tentR_le_one hg.2.2.1 hy x
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans h1

/-- The exponential decay before the entry in an earlier stage. -/
lemma step_decay {f : C(I, 𝕜)} (ho : f o = 0) {β C C' : ℝ} (hβ : β < 1 + lam) (hC1 : 1 ≤ C')
    (hC : lam * C ≤ C' * (1 + lam - β)) (hb : ∀ t : ℝ≥0, ‖S t f‖ ≤ C * Real.exp (-(β * t)) * ‖f‖) (hCC : C ≤ C') (t : ℝ≥0) :
    ‖S' t f‖ ≤ C' * Real.exp (-(β * t)) * ‖f‖ := by
  have ha : 0 < 1 + lam - β := by linarith
  have h1 : ‖vv S y o lam t f‖ ≤ C' * Real.exp (-(β * t)) * ‖f‖ := by
    have h2 := vv_bound H.cont y o hl t.coe_nonneg f 0 (b := ‖f‖) (W := fun s => lam * (C * Real.exp (-(β * s)) * ‖f‖))
      (Φ := fun s => lam * C / (1 + lam - β) * Real.exp ((1 + lam - β) * s) * ‖f‖) (by fun_prop) (fun s => by
        have h3 := ((((hasDerivAt_id s).const_mul (1 + lam - β)).exp).const_mul (lam * C / (1 + lam - β))).mul_const ‖f‖
        have h4 : Real.exp ((1 + lam - β) * s) = Real.exp ((1 + lam) * s) * Real.exp (-(β * s)) := by
          rw [← Real.exp_add]; congr 1; ring
        exact h3.congr_deriv (by simp only [id, mul_one]; rw [h4]; field_simp)) (by simpa using f.norm_coe_le_norm y) (fun s hs _ => by
        rw [ho, mul_zero, sub_zero, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hl]
        have := ((S s.toNNReal f).norm_coe_le_norm y).trans (hb s.toNNReal)
        rw [Real.coe_toNNReal s hs] at this
        exact mul_le_mul_of_nonneg_left this hl)
    rw [sub_zero] at h2
    refine h2.trans ?_
    have h3 : Real.exp (-((1 + lam) * t)) * Real.exp ((1 + lam - β) * t) = Real.exp (-(β * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : 1 ≤ Real.exp ((1 + lam - β) * t) := Real.one_le_exp (by positivity)
    have h5 : lam * C / (1 + lam - β) ≤ C' := (div_le_iff₀ ha).2 hC
    have h6 : ‖f‖ + (lam * C / (1 + lam - β) * Real.exp ((1 + lam - β) * t) * ‖f‖ -
        lam * C / (1 + lam - β) * Real.exp ((1 + lam - β) * 0) * ‖f‖) ≤ C' * Real.exp ((1 + lam - β) * t) * ‖f‖ := by
      rw [mul_zero, Real.exp_zero]
      have h7 : 0 ≤ ‖f‖ := norm_nonneg f
      have h8 : 1 + lam * C / (1 + lam - β) * (Real.exp ((1 + lam - β) * t) - 1) ≤ C' * Real.exp ((1 + lam - β) * t) := by
        nlinarith [mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 h4)]
      nlinarith [mul_le_mul_of_nonneg_right h8 h7]
    refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← h3]; ring
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  obtain ⟨z, -, hz'⟩ := step_conv H hg hy hS x
  rw [hz']
  refine conv_norm_le hy hg.2.2.1 x (((S t f).norm_coe_le_norm z).trans ((hb t).trans ?_)) h1
  gcongr

/-- An eigenvector that vanishes at `o` stays an eigenvector. -/
lemma step_eigen {h : C(I, 𝕜)} (ho : h o = 0) (hb : ∀ t : ℝ≥0, S t h = (Real.exp (-t) : 𝕜) • h) (t : ℝ≥0) :
    S' t h = (Real.exp (-t) : 𝕜) • h := by
  have h1 : vv S y o lam t h = (Real.exp (-t) : 𝕜) * h y := by
    have h2 : ∫ s in (0 : ℝ)..t, (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o) =
        ((Real.exp (lam * t) - 1 : ℝ) : 𝕜) * h y := by
      have h3 := integral_exp_a (𝕜 := 𝕜) (lam - 1) t
      rw [add_sub_cancel] at h3
      rw [← h3, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      beta_reduce
      rw [hb, Real.coe_toNNReal s hs.1, ho, ContinuousMap.smul_apply, smul_eq_mul, add_zero,
        show lam * Real.exp (lam * s) = lam * (Real.exp ((1 + lam) * s) * Real.exp (-s)) by
          rw [← Real.exp_add]; congr 2; ring]
      push_cast; ring
    have h4 : Real.exp (-((1 + lam) * t)) * Real.exp (lam * t) = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
    rw [vv, h2, ← h4]; push_cast; ring
  rw [hS, h1, hb, ContinuousMap.smul_apply, smul_eq_mul, sub_self, zero_smul, add_zero]

end Estimates

end C01
