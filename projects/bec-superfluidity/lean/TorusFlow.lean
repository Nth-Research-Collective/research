import TorusBound

/-! The flow along each periodic line and the bound at positive temperature. -/

noncomputable section

open scoped BigOperators
open Challenge

namespace Bec.TorusFlow

open TorusGeom Corr TorusCorr TorusBound FoldMap

variable {d L : ℕ}

/-- Two points on the same periodic line in the first direction. -/
def SameLine (x y : Torus d L) : Prop := ∀ k, k ≠ 0 → x k = y k

theorem SameLine.symm {x y : Torus d L} (h : SameLine x y) : SameLine y x := fun k hk => (h k hk).symm
theorem SameLine.trans {x y z : Torus d L} (h : SameLine x y) (h' : SameLine y z) : SameLine x z :=
  fun k hk => (h k hk).trans (h' k hk)

theorem sameLine_add (x : Torus d L) : SameLine (x + direction 0) x := fun k hk => by
  simp [direction, hk]

theorem two_ne : ∀ x : Torus d L, x + direction 0 + direction 0 ≠ x := by
  intro x h
  have h₁ := congrFun h 0
  have h₂ : ((2 : ℕ) : ZMod (L + 3)) = 0 := by
    simp only [Pi.add_apply, direction, if_true, add_assoc] at h₁
    have := left_eq_add.mp h₁.symm
    rw [← this]
    norm_num
  have := congrArg ZMod.val h₂
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
  omega

section Phase

variable (a : Torus d L → ℝ)

theorem phase_up (x : Torus d L) : torusPhase a (x + direction 0) x = a x := if_pos rfl

theorem phase_down (x : Torus d L) : torusPhase a x (x + direction 0) = -a x := by
  unfold torusPhase
  rw [if_neg (fun h => two_ne x h.symm), if_pos rfl]

theorem phase_support {x y : Torus d L} (h : torusPhase a x y ≠ 0) :
    x = y + direction 0 ∨ y = x + direction 0 := by
  unfold torusPhase at h
  split_ifs at h with h₁ h₂
  · exact Or.inl h₁
  · exact Or.inr h₂
  · exact absurd rfl h

theorem phase_antisymm : IsAntisymm (torusPhase a) := by
  intro x y
  by_cases h₁ : x = y + direction 0
  · subst h₁
    rw [phase_down, phase_up]
  by_cases h₂ : y = x + direction 0
  · subst h₂
    rw [phase_down, phase_up, neg_neg]
  · unfold torusPhase
    rw [if_neg h₁, if_neg h₂, if_neg h₂, if_neg h₁, neg_zero]

/-- A sum over the partners of a site that carry a phase. -/
theorem sum_phase (f : Torus d L → ℝ) (x : Torus d L)
    (hf : ∀ y, torusPhase a x y = 0 → f y = 0) :
    ∑ y, f y = f (x - direction 0) + f (x + direction 0) := by
  have hne : x - direction 0 ≠ x + direction 0 := by
    intro h
    apply two_ne (x - direction 0)
    rw [sub_add_cancel, ← h]
  rw [← Finset.sum_pair hne]
  refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hf y ?_).symm
  by_contra hn
  apply hy
  rcases phase_support a hn with h | h
  · rw [h, add_sub_cancel_right]
    simp
  · rw [h]
    simp

theorem weight_phase {t : ℝ} {x y : Torus d L} (h : torusPhase a x y ≠ 0) :
    torusWeights t x y = t := weight_pos ⟨0, phase_support a h⟩

/-- Twice the squared norm, as a sum over directed bonds. -/
theorem sum_sq (t : ℝ) : ∑ x, ∑ y, torusWeights t x y * torusPhase a x y ^ 2 =
    2 * t * normSq a := by
  have h (x : Torus d L) : ∑ y, torusWeights t x y * torusPhase a x y ^ 2 =
      t * a (x - direction 0) ^ 2 + t * a x ^ 2 := by
    rw [sum_phase a _ x fun y hy => by rw [hy]; ring]
    have h₁ : torusPhase a x (x - direction 0) = a (x - direction 0) := by
      have := phase_up a (x - direction 0)
      rwa [sub_add_cancel] at this
    rw [h₁, phase_down, weight_pos ⟨0, Or.inl (by rw [sub_add_cancel])⟩,
      weight_pos ⟨0, Or.inr rfl⟩, neg_sq]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : ∑ x : Torus d L, a (x - direction 0) ^ 2 = ∑ x, a x ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (direction 0)) fun x => a x ^ 2
  rw [this]
  unfold normSq
  ring

end Phase

section Flow

open Classical in
/-- Equal flow around the periodic line through the anchor. -/
def flow (t : ℝ) (a : Torus d L → ℝ) (u x y : Torus d L) : ℝ :=
  if SameLine u x then torusWeights t x y * torusPhase a x y / ((L : ℝ) + 3) else 0

variable (t : ℝ) (a : Torus d L → ℝ)

theorem flow_antisymm (u : Torus d L) : IsAntisymm (flow t a u) := by
  intro x y
  by_cases h : torusPhase a x y = 0
  · have h' : torusPhase a y x = 0 := by rw [phase_antisymm a x y, h, neg_zero]
    simp [flow, h, h']
  · have hl : SameLine x y := by
      rcases phase_support a h with h' | h'
      · rw [h']
        exact sameLine_add y
      · rw [h']
        exact (sameLine_add x).symm
    unfold flow
    by_cases hu : SameLine u x
    · rw [if_pos hu, if_pos (hu.trans hl), phase_antisymm a x y, weight_symm t y x]
      ring
    · rw [if_neg hu, if_neg (fun h' => hu (h'.trans hl.symm)), neg_zero]

theorem flow_support (u x y : Torus d L) (h : torusWeights t x y = 0) : flow t a u x y = 0 := by
  simp [flow, h]

theorem flow_div (ha : ∀ x, a (x + direction 0) = a x) (u x : Torus d L) :
    ∑ y, flow t a u x y = 0 := by
  rw [sum_phase a _ x fun y hy => by simp [flow, hy]]
  by_cases hu : SameLine u x
  · unfold flow
    rw [if_pos hu, if_pos hu]
    have h₁ : torusPhase a x (x - direction 0) = a (x - direction 0) := by
      have := phase_up a (x - direction 0)
      rwa [sub_add_cancel] at this
    have h₂ : a (x - direction 0) = a x := by
      have := ha (x - direction 0)
      rwa [sub_add_cancel, eq_comm] at this
    rw [h₁, h₂, phase_down, weight_pos ⟨0, Or.inl (by rw [sub_add_cancel])⟩,
      weight_pos ⟨0, Or.inr rfl⟩]
    ring
  · simp [flow, hu]

open Classical in
/-- A periodic line has as many sites as the side. -/
theorem card_line (x : Torus d L) :
    ((Finset.univ.filter fun u : Torus d L => SameLine u x).card : ℝ) = (L : ℝ) + 3 := by
  have h : (Finset.univ.filter fun u : Torus d L => SameLine u x) =
      Finset.univ.image fun m : ZMod (L + 3) => Function.update x 0 m := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      refine ⟨u 0, ?_⟩
      funext k
      by_cases hk : k = 0
      · subst k
        simp
      · simp [hk, hu k hk]
    · rintro ⟨m, rfl⟩ k hk
      simp [hk]
  rw [h, Finset.card_image_of_injective _ (Function.update_injective x 0), Finset.card_univ, ZMod.card]
  push_cast
  rfl

theorem flow_pairing : ∑ u, ∑ x, ∑ y, torusPhase a x y * flow t a u x y = 2 * t * normSq a := by
  classical
  have hn : (L : ℝ) + 3 ≠ 0 := by positivity
  rw [Finset.sum_comm, ← sum_sq a t]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : ∀ u : Torus d L, torusPhase a x y * flow t a u x y = if SameLine u x then
      torusWeights t x y * torusPhase a x y ^ 2 / ((L : ℝ) + 3) else 0 := by
    intro u
    unfold flow
    split_ifs <;> ring
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_line]
  field_simp

end Flow

section Bound

variable {t μ β : ℝ} (ht : 0 < t) (hb : 0 < β)

include ht hb

theorem symm_ge {x u : Torus d L} (h : SameLine u x) :
    gs d L t μ β ≤ symmCorr (torusWeights t) (fun _ => -μ) β x u := by
  unfold symmCorr
  split_ifs with he
  · exact gs_le_half ht hb
  · have e : u - x = line (u 0 - x 0) := by
      funext k
      by_cases hk : k = 0
      · subst k
        simp [line]
      · simp [line, hk, h k hk]
    rw [corr_eq_G, e]
    exact gs_le ht hb _

/-- The anchor weights along one line. -/
theorem coef_sum (a : Torus d L → ℝ) {x y : Torus d L} (hw : torusWeights t x y ≠ 0) :
    ∑ u, |coef (torusWeights t) (fun _ => -μ) β (flow t a) u x y| ≤
      |torusPhase a x y| / gs d L t μ β ^ 2 := by
  classical
  have hg := gs_pos (d := d) (L := L) (μ := μ) ht hb
  have hn : (0 : ℝ) < (L : ℝ) + 3 := by positivity
  by_cases hp : torusPhase a x y = 0
  · simp [coef, flow, hp]
  have hl : SameLine x y := by
    rcases phase_support a hp with h' | h'
    · rw [h']
      exact sameLine_add y
    · rw [h']
      exact (sameLine_add x).symm
  have hterm (u : Torus d L) : |coef (torusWeights t) (fun _ => -μ) β (flow t a) u x y| ≤
      if SameLine u x then |torusPhase a x y| / gs d L t μ β ^ 2 / ((L : ℝ) + 3) else 0 := by
    unfold coef flow
    split_ifs with hu
    · have h₁ := symm_ge (μ := μ) ht hb hu
      have h₂ := symm_ge (μ := μ) ht hb (hu.trans hl)
      set S₁ := symmCorr (torusWeights t) (fun _ => -μ) β x u
      set S₂ := symmCorr (torusWeights t) (fun _ => -μ) β y u
      have hS₁ : 0 < S₁ := hg.trans_le h₁
      have hS₂ : 0 < S₂ := hg.trans_le h₂
      have e : torusWeights t x y * torusPhase a x y / ((L : ℝ) + 3) /
          (torusWeights t x y * S₁ * S₂) = torusPhase a x y / (S₁ * S₂) / ((L : ℝ) + 3) := by
        field_simp
      rw [e, abs_div, abs_div, abs_of_pos hn, abs_of_pos (mul_pos hS₁ hS₂)]
      refine div_le_div_of_nonneg_right ?_ hn.le
      refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hg 2) ?_
      rw [pow_two]
      exact mul_le_mul h₁ h₂ hg.le hS₁.le
    · simp
  refine (Finset.sum_le_sum fun u _ => hterm u).trans_eq ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_line]
  field_simp

theorem cost_le (a : Torus d L → ℝ) :
    flowCost (torusWeights t) (fun _ => -μ) β (flow t a) ≤
      2 * t * normSq a / gs d L t μ β ^ 4 := by
  have hg := gs_pos (d := d) (L := L) (μ := μ) ht hb
  refine (flowCost_le (fun _ : Torus d L => -μ) (flow t a) _ hb.le (weight_nonneg ht) (weight_diag t)
    fun x y h => coef_sum (μ := μ) ht hb a h).trans ?_
  rw [← sum_sq a t, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : torusWeights t x y = 0
  · simp [h]
  have hxy : x ≠ y := by
    rintro rfl
    exact h (weight_diag t x)
  have hc := corr_le_half (fun _ : Torus d L => -μ) hb.le (weight_nonneg ht) (weight_symm t) hxy
  have h₁ : (|torusPhase a x y| / gs d L t μ β ^ 2) ^ 2 =
      torusPhase a x y ^ 2 / gs d L t μ β ^ 4 := by
    rw [div_pow, sq_abs]
    ring
  rw [h₁, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg ht x y)
  refine mul_le_of_le_one_right (by positivity) (by linarith)

/-- The stiffness bound in terms of the smallest correlation on the axis. -/
theorem stiffness_ge (a : Torus d L → ℝ) (ha : ∀ x, a (x + direction 0) = a x)
    (hpos : 0 < normSq a) : 2 * gs d L t μ β ^ 4 ≤ stiffness t μ β a := by
  have hg := gs_pos (d := d) (L := L) (μ := μ) ht hb
  have hflow := Flow.flow_inequality (fun _ : Torus d L => -μ) hb (weight_nonneg ht) (weight_symm t)
    (weight_diag t) (connected ht) (phase_antisymm a) (flow_antisymm t a) (flow_support t a)
    (flow_div t a ha)
  rw [flow_pairing] at hflow
  have hcost := cost_le (μ := μ) ht hb a
  have hcost₀ := flowCost_nonneg (β := β) (fun _ : Torus d L => -μ) (flow t a) hb.le
    (weight_nonneg ht) (weight_diag t)
  set C := flowCost (torusWeights t) (fun _ => -μ) β (flow t a)
  set Y := curvature (torusWeights t) (fun _ => -μ) (torusPhase a) β with hY
  set N := 2 * t * normSq a with hN
  have hNpos : 0 < N := by positivity
  have hYC : 0 < Y * C := lt_of_lt_of_le (by positivity) hflow
  have hCpos : 0 < C := lt_of_le_of_ne hcost₀ (fun h => by rw [← h, mul_zero] at hYC; exact lt_irrefl _ hYC)
  have hYpos : 0 < Y := pos_of_mul_pos_left hYC hcost₀
  have h₁ : 2 * N ^ 2 ≤ Y * (N / gs d L t μ β ^ 4) :=
    hflow.le.trans (mul_le_mul_of_nonneg_left hcost hYpos.le)
  have hg4 : 0 < gs d L t μ β ^ 4 := pow_pos hg 4
  unfold stiffness
  rw [← hY, ← hN, le_div_iff₀ hNpos]
  rw [← mul_div_assoc, le_div_iff₀ hg4] at h₁
  nlinarith

/-- The hard-core bound at positive temperature. -/
theorem positive_temperature (a : Torus d L → ℝ) (ha : ∀ x, a (x + direction 0) = a x)
    (hpos : 0 < normSq a) (hn : 1 / ((L : ℝ) + 3) < condensate d L t μ β) :
    bound L (condensate d L t μ β) ≤ stiffness t μ β a := by
  refine le_trans ?_ (stiffness_ge ht hb a ha hpos)
  have h := gs_ge ht hb hn
  unfold bound
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le h 4)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end Bound

/-- A transverse profile does not change along the first direction. -/
theorem profile_periodic (q : Torus d L) (α : ℝ) (hq : q 0 = 0) (x : Torus d L) :
    profile q α (x + direction 0) = profile q α x := by
  unfold profile
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    simp [hq]
  · simp [direction, hi]

end Bec.TorusFlow

#print axioms Bec.TorusFlow.positive_temperature
#print axioms Bec.TorusFlow.stiffness_ge
