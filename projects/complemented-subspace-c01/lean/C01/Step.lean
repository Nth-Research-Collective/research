import C01.Interp
set_option linter.all false

/-! # One step of the construction of Section 7

A stage is a semigroup `S` on functions on a closed set `K ⊆ [0,1]`, written as operators on `C[0,1]`:
the values off `K` are interpolated. A step adds the midpoint `y` of a gap to `K`. -/

open Filter Topology Set MeasureTheory
open scoped unitInterval NNReal

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### Affine functions on a gap, and the tent function -/

/-- `g` is affine on `[a, b]`. -/
def Aff (g : I → 𝕜) (a b : I) : Prop := ∀ x, a ≤ x → x ≤ b →
  (((b : ℝ) - a : ℝ) : 𝕜) * g x = (((b : ℝ) - x : ℝ) : 𝕜) * g a + (((x : ℝ) - a : ℝ) : 𝕜) * g b

def tentR (l r y : I) (x : I) : ℝ := max 0 (1 - |(x : ℝ) - y| * (2 / ((r : ℝ) - l)))

variable (𝕜) in
/-- The tent function with the value one at `y` and zero off `(l, r)`. -/
def tent (l r y : I) : C(I, 𝕜) := ⟨fun x => (tentR l r y x : 𝕜), RCLike.continuous_ofReal.comp (by unfold tentR; fun_prop)⟩

section Tent

variable {l r y : I} (hlr : l < r) (hy : (y : ℝ) = ((l : ℝ) + r) / 2)
include hlr hy

lemma tentR_mid : tentR l r y y = 1 := by simp [tentR]

lemma tentR_nonneg (x : I) : 0 ≤ tentR l r y x := le_max_left _ _

lemma tentR_le_one (x : I) : tentR l r y x ≤ 1 := by
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  exact max_le zero_le_one (sub_le_self _ (by positivity))

lemma tentR_out {x : I} (hx : x ≤ l ∨ r ≤ x) : tentR l r y x = 0 := by
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  refine max_eq_left ?_
  have h1 : ((r : ℝ) - l) / 2 ≤ |(x : ℝ) - y| := by
    rcases hx with hx | hx
    · have : (x : ℝ) ≤ l := hx
      exact le_trans (by rw [hy]; linarith) (neg_le_abs _)
    · have : (r : ℝ) ≤ x := hx
      exact le_trans (by rw [hy]; linarith) (le_abs_self _)
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 / ((r : ℝ) - l) by positivity)
  rw [show ((r : ℝ) - l) / 2 * (2 / ((r : ℝ) - l)) = 1 by field_simp] at h2
  linarith

lemma tentR_left {x : I} (h1 : l ≤ x) (h2 : x ≤ y) : ((r : ℝ) - l) * tentR l r y x = 2 * (x - l) := by
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  have h1' : (l : ℝ) ≤ x := h1
  have h2' : (x : ℝ) ≤ y := h2
  have h3 : ((r : ℝ) - l) * (1 - |(x : ℝ) - y| * (2 / ((r : ℝ) - l))) = 2 * (x - l) := by
    rw [abs_of_nonpos (by linarith), hy]; field_simp; ring
  rw [tentR, max_eq_right ?_, h3]
  by_contra h4
  nlinarith [mul_pos_of_neg_of_neg (not_le.1 h4) (neg_lt_zero.2 h)]

lemma tentR_right {x : I} (h1 : y ≤ x) (h2 : x ≤ r) : ((r : ℝ) - l) * tentR l r y x = 2 * (r - x) := by
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  have h1' : (y : ℝ) ≤ x := h1
  have h2' : (x : ℝ) ≤ r := h2
  have h3 : ((r : ℝ) - l) * (1 - |(x : ℝ) - y| * (2 / ((r : ℝ) - l))) = 2 * (r - x) := by
    rw [abs_of_nonneg (by linarith), hy]; field_simp; ring
  rw [tentR, max_eq_right ?_, h3]
  by_contra h4
  nlinarith [mul_pos_of_neg_of_neg (not_le.1 h4) (neg_lt_zero.2 h)]

lemma l_lt_mid : l < y := by rw [← Subtype.coe_lt_coe, hy]; have : (l : ℝ) < r := hlr; linarith
lemma mid_lt_r : y < r := by rw [← Subtype.coe_lt_coe, hy]; have : (l : ℝ) < r := hlr; linarith

lemma Aff.mid {g : I → 𝕜} (hg : Aff g l r) : g y = (g l + g r) / 2 := by
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  have h1 := hg y (l_lt_mid hlr hy).le (mid_lt_r hlr hy).le
  rw [show (r : ℝ) - y = (r - l) / 2 by rw [hy]; ring, show (y : ℝ) - l = (r - l) / 2 by rw [hy]; ring] at h1
  have h2 : (((r : ℝ) - l : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast h.ne'
  refine mul_left_cancel₀ h2 (h1.trans ?_)
  push_cast; ring

/-- Values on the gap are convex combinations of the value at `y` and another value. -/
lemma tent_conv (x : I) : ∃ z, ∀ g : I → 𝕜, Aff g l r →
    g x = ((1 - tentR l r y x : ℝ) : 𝕜) * g z + (tentR l r y x : 𝕜) * g y := by
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  have h2 : (((r : ℝ) - l : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast h.ne'
  rcases le_total x l with hxl | hxl
  · exact ⟨x, fun g _ => by rw [tentR_out hlr hy (Or.inl hxl)]; simp⟩
  rcases le_total r x with hxr | hxr
  · exact ⟨x, fun g _ => by rw [tentR_out hlr hy (Or.inr hxr)]; simp⟩
  rcases le_total x y with hxy | hxy
  · refine ⟨l, fun g hg => mul_left_cancel₀ h2 ((hg x hxl hxr).trans ?_)⟩
    have h3 : (((r : ℝ) - l : ℝ) : 𝕜) * (tentR l r y x : 𝕜) = ((2 * ((x : ℝ) - l) : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, tentR_left hlr hy hxl hxy]
    rw [mul_add, ← mul_assoc, ← mul_assoc, RCLike.ofReal_sub 1, mul_sub, h3, hg.mid hlr hy]
    push_cast; ring
  · refine ⟨r, fun g hg => mul_left_cancel₀ h2 ((hg x hxl hxr).trans ?_)⟩
    have h3 : (((r : ℝ) - l : ℝ) : 𝕜) * (tentR l r y x : 𝕜) = ((2 * ((r : ℝ) - x) : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, tentR_right hlr hy hxy hxr]
    rw [mul_add, ← mul_assoc, ← mul_assoc, RCLike.ofReal_sub 1, mul_sub, h3, hg.mid hlr hy]
    push_cast; ring

lemma aff_tent_left : Aff (tent 𝕜 l r y) l y := by
  intro x h1 h2
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  change _ * (tentR l r y x : 𝕜) = _ * (tentR l r y l : 𝕜) + _ * (tentR l r y y : 𝕜)
  rw [tentR_mid hlr hy, tentR_out hlr hy (Or.inl le_rfl), ← RCLike.ofReal_mul,
    show ((y : ℝ) - l) * tentR l r y x = x - l by
      have := tentR_left hlr hy h1 h2; rw [hy]; linarith]
  simp

lemma aff_tent_right : Aff (tent 𝕜 l r y) y r := by
  intro x h1 h2
  have h : (0 : ℝ) < r - l := sub_pos.2 hlr
  change _ * (tentR l r y x : 𝕜) = _ * (tentR l r y y : 𝕜) + _ * (tentR l r y r : 𝕜)
  rw [tentR_mid hlr hy, tentR_out hlr hy (Or.inr le_rfl), ← RCLike.ofReal_mul,
    show ((r : ℝ) - y) * tentR l r y x = r - x by
      have := tentR_right hlr hy h1 h2; rw [hy]; linarith]
  simp

end Tent

lemma Aff.sub_interval {g : I → 𝕜} {a b c d : I} (hg : Aff g a b) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    Aff g c d := by
  intro x h1 h2
  have h : (0 : ℝ) < b - a := sub_pos.2 hab
  have h2' : (((b : ℝ) - a : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast h.ne'
  have e1 := hg x (hac.trans h1) (h2.trans hdb)
  have e2 := hg c hac (hcd.trans hdb)
  have e3 := hg d (hac.trans hcd) hdb
  refine mul_left_cancel₀ h2' ?_
  push_cast at e1 e2 e3 ⊢
  linear_combination ((d : ℝ) - (c : ℝ) : 𝕜) * e1 - ((d : ℝ) - (x : ℝ) : 𝕜) * e2 - ((x : ℝ) - (c : ℝ) : 𝕜) * e3

lemma Aff.add_smul {g g' : I → 𝕜} {a b : I} (hg : Aff g a b) (hg' : Aff g' a b) (c : 𝕜) :
    Aff (fun x => g x + c * g' x) a b := fun x h1 h2 => by
  have e1 := hg x h1 h2; have e2 := hg' x h1 h2
  linear_combination e1 + c * e2

/-! ### Gaps after a step -/

section Gaps

variable {K : Set I} {l r y : I} (hg : IsGap K l r) (hy : (y : ℝ) = ((l : ℝ) + r) / 2)
include hg hy

lemma gap_left : IsGap (insert y K) l y := by
  refine ⟨mem_insert_of_mem _ hg.1, mem_insert _ _, l_lt_mid hg.2.2.1 hy, fun x hx h => ?_⟩
  rcases hx with rfl | hx
  · exact lt_irrefl _ h.2
  · exact hg.2.2.2 x hx ⟨h.1, h.2.trans (mid_lt_r hg.2.2.1 hy)⟩

lemma gap_right : IsGap (insert y K) y r := by
  refine ⟨mem_insert _ _, mem_insert_of_mem _ hg.2.1, mid_lt_r hg.2.2.1 hy, fun x hx h => ?_⟩
  rcases hx with rfl | hx
  · exact lt_irrefl _ h.1
  · exact hg.2.2.2 x hx ⟨(l_lt_mid hg.2.2.1 hy).trans h.1, h.2⟩

/-- A gap after the step is one of the two halves, or an old gap disjoint from `(l, r)`. -/
lemma gap_cases {a b : I} (h : IsGap (insert y K) a b) :
    (a = l ∧ b = y) ∨ (a = y ∧ b = r) ∨ (IsGap K a b ∧ (b ≤ l ∨ r ≤ a)) := by
  have h1 := l_lt_mid hg.2.2.1 hy
  have h2 := mid_lt_r hg.2.2.1 hy
  obtain ⟨ha, hb, hab, hn⟩ := h
  by_cases hay : a = y
  · subst hay
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    have hbK : b ∈ K := hb.resolve_left hab.ne'
    refine le_antisymm ?_ ?_
    · by_contra h3; exact hn r (mem_insert_of_mem _ hg.2.1) ⟨h2, not_le.1 h3⟩
    · by_contra h3; exact hg.2.2.2 b hbK ⟨h1.trans hab, not_le.1 h3⟩
  by_cases hby : b = y
  · subst hby
    refine Or.inl ⟨?_, rfl⟩
    have haK : a ∈ K := ha.resolve_left hay
    refine le_antisymm ?_ ?_
    · by_contra h3; exact hg.2.2.2 a haK ⟨not_le.1 h3, hab.trans h2⟩
    · by_contra h3; exact hn l (mem_insert_of_mem _ hg.1) ⟨not_le.1 h3, h1⟩
  have haK := ha.resolve_left hay
  have hbK := hb.resolve_left hby
  refine Or.inr (Or.inr ⟨⟨haK, hbK, hab, fun x hx => hn x (mem_insert_of_mem _ hx)⟩, ?_⟩)
  by_contra h3
  push Not at h3
  have h4 : a ≤ l := by by_contra h5; exact hg.2.2.2 a haK ⟨not_le.1 h5, h3.2⟩
  have h5 : r ≤ b := by by_contra h6; exact hg.2.2.2 b hbK ⟨h3.1, not_le.1 h6⟩
  exact hn y (mem_insert _ _) ⟨h4.trans_lt h1, h2.trans_le h5⟩

end Gaps

/-! ### The new value -/

/-- The value (7.1) at `y`, after the substitution `r = t - s`. Here `a = 1 + λ`. -/
def vv (S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)) (y o : I) (lam : ℝ) (t : ℝ) (h : C(I, 𝕜)) : 𝕜 :=
  (Real.exp (-((1 + lam) * t)) : 𝕜) * (h y + ∫ s in (0 : ℝ)..t,
    (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o))

section Value

variable {S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hc : ∀ h, Continuous fun t => S t h) (y o : I) {lam : ℝ}
include hc

lemma continuous_orbit (h : C(I, 𝕜)) (x : I) : Continuous fun s : ℝ => S s.toNNReal h x :=
  (continuous_eval_const x).comp ((hc h).comp continuous_real_toNNReal)

lemma continuous_integrand (h : C(I, 𝕜)) : Continuous fun s : ℝ =>
    (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o) :=
  (RCLike.continuous_ofReal.comp (by fun_prop)).mul ((continuous_const.mul (continuous_orbit hc h y)).add continuous_const)

lemma continuous_vv (h : C(I, 𝕜)) : Continuous fun t => vv S y o lam t h :=
  (RCLike.continuous_ofReal.comp (by fun_prop)).mul (continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ => (continuous_integrand hc y o h).intervalIntegrable _ _) 0))

lemma vv_add (t : ℝ) (h g : C(I, 𝕜)) : vv S y o lam t (h + g) = vv S y o lam t h + vv S y o lam t g := by
  rw [vv, vv, vv, ← mul_add, add_add_add_comm, ← intervalIntegral.integral_add
    ((continuous_integrand hc y o h).intervalIntegrable _ _) ((continuous_integrand hc y o g).intervalIntegrable _ _)]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [map_add, ContinuousMap.add_apply]; ring

omit hc in
lemma vv_smul (t : ℝ) (c : 𝕜) (h : C(I, 𝕜)) : vv S y o lam t (c • h) = c * vv S y o lam t h := by
  rw [vv, vv, mul_left_comm, mul_add c, ← intervalIntegral.integral_const_mul]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring

omit hc in
lemma integral_exp_a (lam t : ℝ) : ∫ s in (0 : ℝ)..t, (((1 + lam) * Real.exp ((1 + lam) * s) : ℝ) : 𝕜) =
    ((Real.exp ((1 + lam) * t) - 1 : ℝ) : 𝕜) := by
  have hcs : Continuous fun s => (1 + lam) * Real.exp ((1 + lam) * s) := by fun_prop
  have h1 := (RCLike.ofRealCLM (K := 𝕜)).intervalIntegral_comp_comm (hcs.intervalIntegrable (μ := volume) 0 t)
  refine h1.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp ((1 + lam) * s))
    (fun s _ => by simpa [mul_comm] using ((hasDerivAt_id s).const_mul (1 + lam)).exp) (hcs.intervalIntegrable _ _)]
  simp

/-- The value minus a constant. -/
lemma vv_sub (hl : 0 ≤ lam) (t : ℝ) (h : C(I, 𝕜)) (c : 𝕜) : vv S y o lam t h - c =
    (Real.exp (-((1 + lam) * t)) : 𝕜) * ((h y - c) + ∫ s in (0 : ℝ)..t,
      (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o - (1 + lam : ℝ) * c)) := by
  have h1 : ∫ s in (0 : ℝ)..t, (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o - (1 + lam : ℝ) * c) =
      (∫ s in (0 : ℝ)..t, (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o)) -
        ((Real.exp ((1 + lam) * t) - 1 : ℝ) : 𝕜) * c := by
    have hcs : Continuous fun s : ℝ => (((1 + lam) * Real.exp ((1 + lam) * s) : ℝ) : 𝕜) * c :=
      (RCLike.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ => (1 + lam) * Real.exp ((1 + lam) * s))).mul
        continuous_const
    rw [← integral_exp_a lam, ← intervalIntegral.integral_mul_const]
    refine Eq.trans ?_ (intervalIntegral.integral_sub ((continuous_integrand hc y o h).intervalIntegrable _ _)
      (hcs.intervalIntegrable _ _))
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce; push_cast; ring
  have h2 : (Real.exp (-((1 + lam) * t)) : 𝕜) * (Real.exp ((1 + lam) * t) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp
  rw [h1, vv]
  push_cast at h2 ⊢
  linear_combination c * h2

/-- The estimate that is used for all properties of the new value. -/
lemma vv_bound (hl : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (h : C(I, 𝕜)) (c : 𝕜) {b : ℝ} {W Φ : ℝ → ℝ} (hW : Continuous W)
    (hΦ : ∀ s, HasDerivAt Φ (Real.exp ((1 + lam) * s) * W s) s) (hb : ‖h y - c‖ ≤ b)
    (hw : ∀ s, 0 ≤ s → s ≤ t → ‖(lam : 𝕜) * S s.toNNReal h y + h o - (1 + lam : ℝ) * c‖ ≤ W s) :
    ‖vv S y o lam t h - c‖ ≤ Real.exp (-((1 + lam) * t)) * (b + (Φ t - Φ 0)) := by
  rw [vv_sub hc y o hl, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb ?_)) (Real.exp_pos _).le
  have hWc : Continuous fun s => Real.exp ((1 + lam) * s) * W s := by fun_prop
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΦ s) (hWc.intervalIntegrable _ _)]
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hWc.intervalIntegrable _ _)
  refine ae_of_all _ fun s hs => ?_
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hw s hs.1.le hs.2) (Real.exp_pos _).le

omit hc in
lemma vv_zero (h : C(I, 𝕜)) : vv S y o lam 0 h = h y := by simp [vv]

/-- The law of the new value after the time `d`. -/
lemma vv_shift {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (h : C(I, 𝕜)) : vv S y o lam (t + d) h =
    (Real.exp (-((1 + lam) * t)) : 𝕜) * (vv S y o lam d h + ∫ s in (0 : ℝ)..t,
      (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S (s + d).toNNReal h y + h o)) := by
  have hi := fun a b : ℝ => (continuous_integrand (lam := lam) hc y o h).intervalIntegrable (μ := volume) a b
  have h1 : ∫ s in (0 : ℝ)..t, (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S (s + d).toNNReal h y + h o) =
      (Real.exp (-((1 + lam) * d)) : 𝕜) * ∫ s in d..(t + d),
        (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o) := by
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
      (fun s : ℝ => (Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o)) d
    rw [zero_add] at h2
    rw [← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  have h3 : (Real.exp (-((1 + lam) * (t + d))) : 𝕜) = (Real.exp (-((1 + lam) * t)) : 𝕜) * (Real.exp (-((1 + lam) * d)) : 𝕜) := by
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [h1, vv, vv, h3, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 d) (hi d (t + d))]
  ring

end Value

end C01
