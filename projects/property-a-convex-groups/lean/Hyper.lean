import Challenge
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lemma 3.1: hyperconvex spaces satisfy the radial hypotheses

The nonexpansive projection `P` onto self-dual distance functions is the limit of the iterates
of `T f = (f + f*) / 2`.
-/

open Set Metric Filter
open scoped Topology

universe u

namespace PropA

namespace Hyper

variable {X : Type u} [MetricSpace X]

/-- Admissible functions: `f z + f w ≥ d(z,w)`. -/
def Adm (f : X → ℝ) : Prop := ∀ z w, dist z w ≤ f z + f w

/-- The dual `f*(z) = sup_w (d(z,w) - f w)`. -/
noncomputable def dual (f : X → ℝ) (z : X) : ℝ := ⨆ w, (dist z w - f w)

/-- `T f = (f + f*) / 2`. -/
noncomputable def T (f : X → ℝ) (z : X) : ℝ := (f z + dual f z) / 2

variable {f g : X → ℝ}

lemma T_apply (f : X → ℝ) (z : X) : T f z = (f z + dual f z) / 2 := rfl

lemma Adm.nonneg (h : Adm f) (z : X) : 0 ≤ f z := by
  have := h z z; rw [dist_self] at this; linarith

lemma Adm.bdd (h : Adm f) (z : X) : BddAbove (range fun w => dist z w - f w) :=
  ⟨f z, by rintro _ ⟨w, rfl⟩; have := h z w; dsimp only; linarith⟩

lemma Adm.le_dual (h : Adm f) (z w : X) : dist z w - f w ≤ dual f z := le_ciSup (h.bdd z) w

lemma Adm.dual_le (h : Adm f) (z : X) : dual f z ≤ f z := by
  have : Nonempty X := ⟨z⟩
  exact ciSup_le fun w => by linarith [h z w]

lemma Adm.T_adm (h : Adm f) : Adm (T f) := fun z w => by
  have h1 := h.le_dual z w
  have h2 := h.le_dual w z
  rw [dist_comm] at h2
  unfold T; linarith

lemma Adm.T_le (h : Adm f) (z : X) : T f z ≤ f z := by
  have := h.dual_le z; unfold T; linarith

lemma dual_anti (hf : Adm f) (h : ∀ z, f z ≤ g z) (z : X) : dual g z ≤ dual f z := by
  have : Nonempty X := ⟨z⟩
  exact ciSup_le fun w => (by linarith [h w] : _ ≤ dist z w - f w).trans (hf.le_dual z w)

lemma dual_sub_le {c : ℝ} (hg : Adm g) (h : ∀ z, g z ≤ f z + c) (z : X) :
    dual f z ≤ dual g z + c := by
  have : Nonempty X := ⟨z⟩
  exact ciSup_le fun w => by linarith [h w, hg.le_dual z w]

lemma iter_adm (h : Adm f) (n : ℕ) : Adm (T^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.T_adm

lemma iter_succ_le (h : Adm f) (n : ℕ) (z : X) : T^[n + 1] f z ≤ T^[n] f z := by
  rw [Function.iterate_succ_apply']; exact (iter_adm h n).T_le z

/-- The gap `T^n f - (T^n f)*` halves at each step. -/
lemma gap_le (h : Adm f) (n : ℕ) (z : X) :
    T^[n] f z - dual (T^[n] f) z ≤ (f z - dual f z) * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : dual (T^[n] f) z ≤ dual (T^[n + 1] f) z :=
      dual_anti (iter_adm h (n + 1)) (iter_succ_le h n) z
    have h2 : T^[n + 1] f z = (T^[n] f z + dual (T^[n] f) z) / 2 := by
      rw [Function.iterate_succ_apply']; rfl
    rw [h2, pow_succ]; linarith

/-- The projection `P f = lim T^n f`. -/
noncomputable def P (f : X → ℝ) (z : X) : ℝ := ⨅ n, T^[n] f z

lemma tendsto_P (h : Adm f) (z : X) : Tendsto (fun n => T^[n] f z) atTop (𝓝 (P f z)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => iter_succ_le h n z)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (iter_adm h n).nonneg z⟩

lemma P_le (h : Adm f) (n : ℕ) (z : X) : P f z ≤ T^[n] f z :=
  ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (iter_adm h n).nonneg z⟩ n

lemma P_adm (h : Adm f) : Adm (P f) := fun z w =>
  ge_of_tendsto' ((tendsto_P h z).add (tendsto_P h w)) fun n => iter_adm h n z w

/-- `P f` is self-dual. -/
lemma P_le_dual (h : Adm f) (z : X) : P f z ≤ dual (P f) z := by
  have h1 : Tendsto (fun n : ℕ => T^[n] f z - (f z - dual f z) * (1 / 2) ^ n) atTop
      (𝓝 (P f z - (f z - dual f z) * 0)) :=
    (tendsto_P h z).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_mul _)
  rw [mul_zero, sub_zero] at h1
  refine le_of_tendsto' h1 fun n => ?_
  have h2 := gap_le h n z
  have h3 := dual_anti (P_adm h) (P_le h n) z
  linarith

/-- `P` is nonexpansive. -/
lemma P_sub_le {c : ℝ} (hf : Adm f) (hg : Adm g) (h1 : ∀ z, f z ≤ g z + c)
    (h2 : ∀ z, g z ≤ f z + c) (z : X) : P f z ≤ P g z + c := by
  have h : ∀ n : ℕ, (∀ z, T^[n] f z ≤ T^[n] g z + c) ∧ ∀ z, T^[n] g z ≤ T^[n] f z + c := by
    intro n
    induction n with
    | zero => exact ⟨h1, h2⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      constructor <;> intro z <;> rw [T_apply, T_apply]
      · linarith [ih.1 z, dual_sub_le (iter_adm hg n) ih.2 z]
      · linarith [ih.2 z, dual_sub_le (iter_adm hf n) ih.1 z]
  exact le_of_tendsto_of_tendsto' (tendsto_P hf z) ((tendsto_P hg z).add_const c)
    fun n => (h n).1 z

lemma adm_dist (p : X) : Adm fun z => dist p z := fun z w => dist_triangle_left z w p

/-- Distance functions are fixed by `P`. -/
lemma P_dist (p : X) : P (fun z => dist p z) = fun z => dist p z := by
  have h1 : T (fun z => dist p z) = fun z => dist p z := by
    ext z
    have h2 := (adm_dist p).dual_le z
    have h3 := (adm_dist p).le_dual z p
    rw [dist_self, sub_zero, dist_comm] at h3
    unfold T; linarith
  ext z
  have : ∀ n : ℕ, T^[n] (fun z => dist p z) = fun z => dist p z := fun n =>
    Function.iterate_fixed h1 n
  simp [P, this]

end Hyper

open Hyper in
theorem lemma_3_1 : Lemma_3_1.{u} := by
  intro X _ _ δ hδ hX
  -- the input `(1 - t) d_p + t d_x`
  let h : ℝ → X → X → X → ℝ := fun t p x z => (1 - t) * dist p z + t * dist x z
  have hadm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p x, Adm (h t p x) := by
    intro t ht p x z w
    have h1 := adm_dist p z w
    have h2 := adm_dist x z w
    have h3 : 0 ≤ 1 - t := by linarith [ht.2]
    simp only [h]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 ht.1]
  have hex : ∀ t p x, ∃ q : X, t ∈ Icc (0 : ℝ) 1 → ∀ z, dist z q ≤ P (h t p x) z + δ := by
    intro t p x
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨q, hq⟩ := hX X id (P (h t p x)) (P_adm (hadm t ht p x)).nonneg
        (P_adm (hadm t ht p x))
      exact ⟨q, fun _ => hq⟩
    · exact ⟨p, fun h => absurd h ht⟩
  choose m hm using hex
  refine ⟨m, fun t ht p x y => ?_⟩
  have h0 : 0 ≤ 1 - t := by linarith [ht.2]
  have hq := hm t p x ht
  have hq' := hm t p y ht
  have hP : ∀ (p' : X) (c : ℝ), (∀ z, h t p x z ≤ dist p' z + c) →
      (∀ z, dist p' z ≤ h t p x z + c) → P (h t p x) p' ≤ c := by
    intro p' c h1 h2
    have := P_sub_le (hadm t ht p x) (adm_dist p') h1 h2 p'
    simpa only [P_dist, dist_self, zero_add] using this
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hP p (t * dist p x) (fun z => ?_) (fun z => ?_)
    · linarith [hq p]
    · have := dist_triangle_left x z p
      simp only [h]; nlinarith [mul_le_mul_of_nonneg_left this ht.1, ht.1]
    · have := dist_triangle p x z
      simp only [h]; nlinarith [mul_le_mul_of_nonneg_left this ht.1]
  · have h1 := hP x ((1 - t) * dist p x) (fun z => ?_) (fun z => ?_)
    · linarith [hq x]
    · have := dist_triangle p x z
      simp only [h]; nlinarith [mul_le_mul_of_nonneg_left this h0]
    · have := dist_triangle_left x z p
      simp only [h]; nlinarith [mul_le_mul_of_nonneg_left this h0]
  · -- `d(q,q') ≤ g_x(q') + δ ≤ g_y(q') + t d(x,y) + δ`, and `g_y(q') ≤ d(q',q') + δ`
    have h1 : P (h t p x) (m t p y) ≤ P (h t p y) (m t p y) + t * dist x y := by
      refine P_sub_le (hadm t ht p x) (hadm t ht p y) (fun z => ?_) (fun z => ?_) _
      · have := dist_triangle x y z
        simp only [h]; nlinarith [mul_le_mul_of_nonneg_left this ht.1]
      · have := dist_triangle_left y z x
        simp only [h]; nlinarith [mul_le_mul_of_nonneg_left this ht.1]
    have h2 : P (h t p y) (m t p y) ≤ δ := by
      refine (P_le_dual (hadm t ht p y) _).trans ?_
      refine ciSup_le fun w => ?_
      have := hq' w
      rw [dist_comm] at this
      linarith
    have h3 := hq (m t p y)
    rw [dist_comm] at h3
    linarith

end PropA
