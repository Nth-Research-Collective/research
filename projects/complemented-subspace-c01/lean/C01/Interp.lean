import C01.Integrate
set_option linter.all false

/-! # Affine interpolation in the gaps of a closed subset of the interval

`e : Y → [0,1]` is an embedding of a compact space onto a closed set that contains `0` and `1`. For
`g ∈ C(Y)` the function `interp e g` equals `g` on the closed set and is affine on every gap. -/

open Filter Topology Set
open scoped unitInterval NNReal

noncomputable section

namespace C01

/-- `|f x - f y| ≤ ε + C |x - y|`, for each `ε`. -/
def Almost {Z W : Type*} [PseudoMetricSpace Z] [SeminormedAddCommGroup W] (f : Z → W) (ε C : ℝ) : Prop :=
  ∀ x y, ‖f x - f y‖ ≤ ε + C * dist x y

lemma continuous_of_almost {Z W : Type*} [PseudoMetricSpace Z] [SeminormedAddCommGroup W] {f : Z → W}
    (h : ∀ ε > 0, ∃ C, 0 ≤ C ∧ Almost f ε C) : Continuous f := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  obtain ⟨C, hC, h⟩ := h (ε / 2) (by positivity)
  refine ⟨ε / (2 * (C + 1)), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm]
  refine (h y x).trans_lt ?_
  have h1 : C * dist y x ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hy.le hC
  have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

section Embedding

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {e : Y → I} (he : Continuous e)
  (h0 : ∃ y, e y = 0) (h1 : ∃ y, e y = 1)
include he h0 h1

/-- The nearest point on the left. -/
lemma exists_left (x : I) : ∃ y, e y ≤ x ∧ ∀ y', e y' ≤ x → e y' ≤ e y := by
  have hc : IsCompact {y | e y ≤ x} := (isClosed_le he continuous_const).isCompact
  obtain ⟨y0, hy0⟩ := h0
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn ⟨y0, by rw [mem_setOf_eq, hy0]; exact unitInterval.nonneg'⟩ he.continuousOn
  exact ⟨y, hy, fun y' h => hm h⟩

/-- The nearest point on the right. -/
lemma exists_right (x : I) : ∃ y, x ≤ e y ∧ ∀ y', x ≤ e y' → e y ≤ e y' := by
  have hc : IsCompact {y | x ≤ e y} := (isClosed_le continuous_const he).isCompact
  obtain ⟨y0, hy0⟩ := h1
  obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn ⟨y0, by rw [mem_setOf_eq, hy0]; exact unitInterval.le_one'⟩ he.continuousOn
  exact ⟨y, hy, fun y' h => hm h⟩

end Embedding

/-- An embedding onto a closed subset of the interval that contains both endpoints. -/
structure IEmb (Y : Type*) [TopologicalSpace Y] where
  toFun : Y → I
  cont : Continuous toFun
  inj : Function.Injective toFun
  zero : ∃ y, toFun y = 0
  one : ∃ y, toFun y = 1

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (e : IEmb Y)

instance : CoeFun (IEmb Y) fun _ => Y → I := ⟨IEmb.toFun⟩

namespace IEmb

def l (x : I) : Y := (exists_left e.cont e.zero e.one x).choose
def r (x : I) : Y := (exists_right e.cont e.zero e.one x).choose

lemma l_le (x : I) : e (e.l x) ≤ x := (exists_left e.cont e.zero e.one x).choose_spec.1
lemma le_l {x : I} {y : Y} (h : e y ≤ x) : e y ≤ e (e.l x) := (exists_left e.cont e.zero e.one x).choose_spec.2 y h
lemma le_r (x : I) : x ≤ e (e.r x) := (exists_right e.cont e.zero e.one x).choose_spec.1
lemma r_le {x : I} {y : Y} (h : x ≤ e y) : e (e.r x) ≤ e y := (exists_right e.cont e.zero e.one x).choose_spec.2 y h

lemma l_apply (y : Y) : e.l (e y) = y := e.inj (le_antisymm (e.l_le _) (e.le_l le_rfl))
lemma r_apply (y : Y) : e.r (e y) = y := e.inj (le_antisymm (e.r_le le_rfl) (e.le_r _))

/-- The barycentric coordinate of `x` in its gap. -/
def θ (x : I) : ℝ := ((x : ℝ) - e (e.l x)) / ((e (e.r x) : ℝ) - e (e.l x))

lemma l_le' (x : I) : (e (e.l x) : ℝ) ≤ x := e.l_le x
lemma le_r' (x : I) : (x : ℝ) ≤ e (e.r x) := e.le_r x

lemma θ_nonneg (x : I) : 0 ≤ e.θ x :=
  div_nonneg (sub_nonneg.2 (e.l_le' x)) (sub_nonneg.2 ((e.l_le' x).trans (e.le_r' x)))

lemma θ_le_one (x : I) : e.θ x ≤ 1 :=
  div_le_one_of_le₀ (sub_le_sub_right (e.le_r' x) _) (sub_nonneg.2 ((e.l_le' x).trans (e.le_r' x)))

lemma θ_mul (x : I) : e.θ x * ((e (e.r x) : ℝ) - e (e.l x)) = x - e (e.l x) := by
  by_cases h : (e (e.r x) : ℝ) - e (e.l x) = 0
  · have h2 := e.l_le' x; have h3 := e.le_r' x
    rw [h, mul_zero]; linarith
  · exact div_mul_cancel₀ _ h

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The interpolated function. -/
def ext (g : Y → 𝕜) (x : I) : 𝕜 := ((1 - e.θ x : ℝ) : 𝕜) * g (e.l x) + ((e.θ x : ℝ) : 𝕜) * g (e.r x)

lemma ext_apply (g : Y → 𝕜) (y : Y) : e.ext g (e y) = g y := by
  rw [ext, l_apply, r_apply, ← add_mul, ← RCLike.ofReal_add]; simp

lemma norm_ext_le {g : Y → 𝕜} {C : ℝ} (h : ∀ y, ‖g y‖ ≤ C) (x : I) : ‖e.ext g x‖ ≤ C := by
  have h1 := e.θ_nonneg x; have h2 := e.θ_le_one x
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h2)]
  have h3 := mul_le_mul_of_nonneg_left (h (e.l x)) (sub_nonneg.2 h2)
  have h4 := mul_le_mul_of_nonneg_left (h (e.r x)) h1
  linarith

/-- The distance to the value at the right end of the gap, and at the left end. -/
lemma ext_sub (g : Y → 𝕜) (x : I) : e.ext g x - g (e.l x) = ((e.θ x : ℝ) : 𝕜) * (g (e.r x) - g (e.l x)) := by
  rw [ext]; push_cast; ring

lemma ext_sub' (g : Y → 𝕜) (x : I) : g (e.r x) - e.ext g x = ((1 - e.θ x : ℝ) : 𝕜) * (g (e.r x) - g (e.l x)) := by
  rw [ext]; push_cast; ring

/-- The estimate for `g` on the closed set gives an estimate for the interpolated function. -/
lemma almost_ext {g : Y → 𝕜} {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : ∀ y y', ‖g y - g y'‖ ≤ ε + C * |(e y : ℝ) - e y'|) : Almost (e.ext g) (3 * ε) C := by
  -- half statements for one point
  have hgap : ∀ x, ‖g (e.r x) - g (e.l x)‖ ≤ ε + C * ((e (e.r x) : ℝ) - e (e.l x)) := fun x => by
    have := h (e.r x) (e.l x)
    rwa [abs_of_nonneg (sub_nonneg.2 ((e.l_le' x).trans (e.le_r' x)))] at this
  have hL : ∀ x, ‖e.ext g x - g (e.l x)‖ ≤ ε + C * ((x : ℝ) - e (e.l x)) := fun x => by
    rw [ext_sub, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (e.θ_nonneg x), ← e.θ_mul x]
    have h1 := mul_le_mul_of_nonneg_left (hgap x) (e.θ_nonneg x)
    have h2 := mul_le_mul_of_nonneg_right (e.θ_le_one x) hε
    linarith
  have hR : ∀ x, ‖g (e.r x) - e.ext g x‖ ≤ ε + C * ((e (e.r x) : ℝ) - x) := fun x => by
    rw [ext_sub', norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 (e.θ_le_one x))]
    have h1 := mul_le_mul_of_nonneg_left (hgap x) (sub_nonneg.2 (e.θ_le_one x))
    have h2 := mul_le_mul_of_nonneg_right (e.θ_nonneg x) hε
    have h3 := e.θ_mul x
    have h4 : (e (e.r x) : ℝ) - x = (1 - e.θ x) * ((e (e.r x) : ℝ) - e (e.l x)) := by linarith
    rw [h4]; linarith
  have key : ∀ x y : I, x < y → ‖e.ext g y - e.ext g x‖ ≤ 3 * ε + C * ((y : ℝ) - x) := by
    intro x y hxy
    have hxy' : (x : ℝ) < y := hxy
    rcases le_or_gt (e (e.r x)) y with hr | hr
    · -- a point of the set lies between
      have h1 : (e (e.r x) : ℝ) ≤ e (e.l y) := e.le_l hr
      have h2 := h (e.l y) (e.r x)
      rw [abs_of_nonneg (sub_nonneg.2 h1)] at h2
      have h3 : e.ext g y - e.ext g x = (e.ext g y - g (e.l y)) + (g (e.l y) - g (e.r x)) + (g (e.r x) - e.ext g x) := by ring
      rw [h3]
      refine (norm_add₃_le).trans ?_
      have := hL y; have := hR x
      linarith
    · -- the same gap
      have hlx : e.l y = e.l x := by
        refine e.inj (le_antisymm (e.le_l ?_) (e.le_l ((e.l_le x).trans hxy.le)))
        by_contra hcon
        exact absurd ((e.r_le (not_le.1 hcon).le).trans (e.l_le y)) (not_le.2 hr)
      have hrx : e.r y = e.r x := by
        refine e.inj (le_antisymm (e.r_le hr.le) (e.r_le (hxy.le.trans (e.le_r y))))
      have h1 : e.ext g y - e.ext g x = ((e.θ y - e.θ x : ℝ) : 𝕜) * (g (e.r x) - g (e.l x)) := by
        have h2 := e.ext_sub g y; have h3 := e.ext_sub g x
        rw [hlx, hrx] at h2
        push_cast; linear_combination h2 - h3
      have hθ : (e.θ y - e.θ x) * ((e (e.r x) : ℝ) - e (e.l x)) = y - x := by
        have h2 := e.θ_mul y; have h3 := e.θ_mul x
        rw [hlx, hrx] at h2; linarith
      have hpos : (0 : ℝ) < (e (e.r x) : ℝ) - e (e.l x) := by
        have := e.l_le' x; have : (y : ℝ) < e (e.r x) := hr; linarith
      have h4 : 0 ≤ e.θ y - e.θ x := by
        by_contra hcon
        have := mul_neg_of_neg_of_pos (not_le.1 hcon) hpos
        linarith
      have h5 : e.θ y - e.θ x ≤ 1 := by linarith [e.θ_le_one y, e.θ_nonneg x]
      rw [h1, norm_mul, RCLike.norm_ofReal, abs_of_nonneg h4]
      have h6 := mul_le_mul_of_nonneg_left (hgap x) h4
      have h7 := mul_le_mul_of_nonneg_right h5 hε
      have h8 : (e.θ y - e.θ x) * (C * ((e (e.r x) : ℝ) - e (e.l x))) = C * (y - x) := by rw [← hθ]; ring
      nlinarith
  intro x y
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [norm_sub_rev, dist_comm]
    refine (key x y hxy).trans (le_of_eq ?_)
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_of_lt hxy : (x : ℝ) ≤ y))]
  · simp; positivity
  · refine (key y x hxy).trans (le_of_eq ?_)
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_of_lt hxy : (y : ℝ) ≤ x))]

lemma isClosedEmbedding : IsClosedEmbedding e := e.cont.isClosedEmbedding e.inj

/-- A continuous function on `Y` satisfies the estimate. -/
lemma exists_almost (g : C(Y, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ y y', ‖g y - g y'‖ ≤ ε + C * |(e y : ℝ) - e y'| := by
  -- transfer the metric of the interval
  letI : MetricSpace Y := MetricSpace.induced e e.inj inferInstance |>.replaceTopology e.isClosedEmbedding.isInducing.eq_induced
  have hd : ∀ y y' : Y, dist y y' = |(e y : ℝ) - e y'| := fun _ _ => rfl
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  refine ⟨2 * ‖g‖ / δ, by positivity, fun y y' => ?_⟩
  rw [← hd]
  rcases lt_or_ge (dist y y') δ with h1 | h1
  · have h2 := h h1
    rw [dist_eq_norm] at h2
    have : 0 ≤ 2 * ‖g‖ / δ * dist y y' := by positivity
    linarith
  · have h2 : ‖g y - g y'‖ ≤ 2 * ‖g‖ := by
      have := (norm_sub_le (g y) (g y')).trans (add_le_add (g.norm_coe_le_norm y) (g.norm_coe_le_norm y'))
      linarith
    have h3 : 2 * ‖g‖ ≤ 2 * ‖g‖ / δ * dist y y' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

lemma continuous_ext (g : C(Y, 𝕜)) : Continuous (e.ext g) := continuous_of_almost fun ε hε => by
  obtain ⟨C, hC, h⟩ := e.exists_almost g (show 0 < ε / 3 by positivity)
  refine ⟨C, hC, ?_⟩
  have := e.almost_ext (by positivity) hC h
  rwa [show 3 * (ε / 3) = ε by ring] at this

variable (𝕜) in
/-- The interpolation operator `C(Y) → C[0,1]`. -/
def extOp : C(Y, 𝕜) →ₗᵢ[𝕜] C(I, 𝕜) where
  toFun g := ⟨e.ext g, e.continuous_ext g⟩
  map_add' g g' := by ext x; simp [ext]; ring
  map_smul' a g := by ext x; simp [ext]; ring
  norm_map' g := le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => e.norm_ext_le g.norm_coe_le_norm x)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => by
      have := (⟨e.ext g, e.continuous_ext g⟩ : C(I, 𝕜)).norm_coe_le_norm (e y)
      change ‖e.ext g (e y)‖ ≤ _ at this
      rwa [ext_apply] at this)

lemma extOp_apply (g : C(Y, 𝕜)) (x : I) :
    e.extOp 𝕜 g x = ((1 - e.θ x : ℝ) : 𝕜) * g (e.l x) + ((e.θ x : ℝ) : 𝕜) * g (e.r x) := rfl

lemma extOp_emb (g : C(Y, 𝕜)) (y : Y) : e.extOp 𝕜 g (e y) = g y := e.ext_apply g y

lemma delta_extOp (x : I) : (delta 𝕜 x).comp (e.extOp 𝕜).toContinuousLinearMap =
    ((1 - e.θ x : ℝ) : 𝕜) • delta 𝕜 (e.l x) + ((e.θ x : ℝ) : 𝕜) • delta 𝕜 (e.r x) := by
  ext g; rfl

end IEmb

end C01
