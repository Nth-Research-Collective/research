import TorusGeom

/-! Coordinate monotonicity and the decay of correlations along a line. -/

noncomputable section

open scoped BigOperators
open Challenge

namespace Bec.TorusCorr

open TorusGeom Corr

variable {d L : ℕ}

/-- The correlation at a displacement. -/
def G (t μ β : ℝ) (r : Torus d L) : ℝ := corr (torusWeights t) (fun _ => -μ) β 0 r

/-- A point on the first coordinate axis. -/
def line (m : ZMod (L + 3)) : Torus d L := fun k => if k = 0 then m else 0

theorem corr_eq_G (t μ β : ℝ) (x y : Torus d L) :
    corr (torusWeights t) (fun _ => -μ) β x y = G t μ β (y - x) := by
  have h := corr_relabel (β := β) (fun _ => -μ) (Equiv.addRight (-x)) (weight_add t (-x))
    (fun _ => rfl) x y
  rw [← h, G]
  simp [sub_eq_add_neg]

theorem G_neg_coord (t μ β : ℝ) (i : Fin (d + 1)) (r : Torus d L) :
    G t μ β (Function.update r i (-r i)) = G t μ β r := by
  have h := corr_relabel (β := β) (fun _ => -μ) ⟨flipC i 0, flipC i 0, refl_refl i 0, refl_refl i 0⟩
    (weight_refl (d := d) (L := L) t i 0) (fun _ => rfl) 0 r
  change corr _ _ _ (flipC i 0 0) (flipC i 0 r) = _ at h
  have h₀ : flipC i 0 (0 : Torus d L) = 0 := by
    funext k
    by_cases hk : k = i <;> simp [flipC, hk]
  have h₁ : flipC i 0 r = Function.update r i (-r i) := by simp [flipC]
  rw [h₀, h₁] at h
  exact h

section

variable {t μ β : ℝ} (ht : 0 < t) (hb : 0 ≤ β)

include ht hb

/-- One reflection step in coordinate `i`. -/
theorem G_step (i : Fin (d + 1)) (r : Torus d L) {j : ℕ} (hj : j < (L + 3) / 2) :
    G t μ β (Function.update r i ((j + 1 : ℕ) : ZMod (L + 3))) ≤
      G t μ β (Function.update r i (j : ZMod (L + 3))) := by
  have hx : (mirror (d := d) t μ i (j : ZMod (L + 3))).A 0 := by
    change ((j : ZMod (L + 3)) - 0).val < _
    rw [sub_zero, ZMod.val_natCast_of_lt (by omega)]
    exact hj
  have hy : (mirror (d := d) t μ i (j : ZMod (L + 3))).A
      (Function.update r i (j : ZMod (L + 3))) := by
    change ((j : ZMod (L + 3)) - Function.update r i (j : ZMod (L + 3)) i).val < _
    rw [Function.update_self, sub_self, ZMod.val_zero]
    omega
  have h := Reflect.corr_mirror_le _ hb (weight_nonneg ht) hx hy
  have e : (mirror (d := d) t μ i (j : ZMod (L + 3))).θ (Function.update r i (j : ZMod (L + 3))) =
      Function.update r i ((j + 1 : ℕ) : ZMod (L + 3)) := by
    change flipC i _ _ = _
    unfold flipC
    rw [Function.update_self, Function.update_idem]
    congr 1
    push_cast
    ring
  rw [e] at h
  exact h

theorem G_antitone (i : Fin (d + 1)) (r : Torus d L) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ (L + 3) / 2) :
    G t μ β (Function.update r i (k : ZMod (L + 3))) ≤
      G t μ β (Function.update r i (j : ZMod (L + 3))) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (G_step ht hb i r (by omega)).trans (ih (by omega))

theorem G_coord_zero (i : Fin (d + 1)) (r : Torus d L) :
    G t μ β r ≤ G t μ β (Function.update r i 0) := by
  have hv := val_lt (r i)
  by_cases h : (r i).val ≤ (L + 3) / 2
  · have h' := G_antitone (μ := μ) ht hb i r (Nat.zero_le _) h
    rwa [ZMod.natCast_zmod_val, Function.update_eq_self, Nat.cast_zero] at h'
  · have h' := G_antitone (μ := μ) ht hb i r (Nat.zero_le _)
      (show L + 3 - (r i).val ≤ (L + 3) / 2 by omega)
    have e : ((L + 3 - (r i).val : ℕ) : ZMod (L + 3)) = -r i := by
      rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rwa [e, G_neg_coord, Nat.cast_zero] at h'

/-- Dropping the other coordinates does not decrease the correlation. -/
theorem G_le_line (r : Torus d L) : G t μ β r ≤ G t μ β (line (r 0) : Torus d L) := by
  have h (s : Finset (Fin (d + 1))) :
      G t μ β r ≤ G t μ β fun k => if k ∈ s then 0 else r k := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine ih.trans ((G_coord_zero ht hb a _).trans_eq ?_)
      congr 1
      funext k
      by_cases hk : k = a
      · subst k
        simp
      · simp [hk]
  refine (h (Finset.univ.erase 0)).trans_eq ?_
  congr 1
  funext k
  by_cases hk : k = 0
  · subst k
    simp [line]
  · simp [line, hk]

end

/-! ### The first axis -/

theorem line_eq (m : ZMod (L + 3)) : (line m : Torus d L) = Function.update (0 : Torus d L) 0 m := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [line]
  · simp [line, hk]

/-- Correlations along the first axis. -/
def g (d L : ℕ) (t μ β : ℝ) (j : ℕ) : ℝ := G t μ β (line (j : ZMod (L + 3)) : Torus d L)

/-- The smallest correlation on the axis. -/
def gs (d L : ℕ) (t μ β : ℝ) : ℝ := g d L t μ β ((L + 3) / 2)

theorem line_ne {i j : ℕ} (hi : i < L + 3) (hj : j < L + 3) (h : i ≠ j) :
    (line (i : ZMod (L + 3)) : Torus d L) ≠ line (j : ZMod (L + 3)) := by
  intro he
  have := congrArg ZMod.val (congrFun he 0)
  simp only [line, if_true] at this
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  exact h this

theorem line_zero : (line ((0 : ℕ) : ZMod (L + 3)) : Torus d L) = 0 := by
  funext k
  simp [line]

section

variable {t μ β : ℝ} (ht : 0 < t) (hb : 0 < β)

include ht hb

theorem g_pos (j : ℕ) : 0 < g d L t μ β j :=
  Gibbs.corr_pos _ hb (weight_nonneg ht) (weight_diag t) (connected ht) _ _

theorem g_antitone {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ (L + 3) / 2) :
    g d L t μ β k ≤ g d L t μ β j := by
  unfold g
  rw [line_eq, line_eq]
  exact G_antitone ht hb.le 0 0 hjk hk

theorem g_le_half {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j < L + 3) : g d L t μ β j ≤ 1 / 2 := by
  refine corr_le_half _ hb.le (weight_nonneg ht) (weight_symm t) ?_
  have := line_ne (d := d) (L := L) (i := 0) (j := j) (by omega) h₂ (by omega)
  rwa [line_zero] at this

/-- Every correlation on the axis is at least the one at half the side. -/
theorem gs_le (m : ZMod (L + 3)) : gs d L t μ β ≤ G t μ β (line m : Torus d L) := by
  have hv := val_lt m
  by_cases h : m.val ≤ (L + 3) / 2
  · have h' := g_antitone (d := d) (μ := μ) ht hb h le_rfl
    unfold g at h'
    rwa [ZMod.natCast_zmod_val] at h'
  · have h' := g_antitone (d := d) (μ := μ) ht hb (show L + 3 - m.val ≤ (L + 3) / 2 by omega) le_rfl
    have e : ((L + 3 - m.val : ℕ) : ZMod (L + 3)) = -m := by
      rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    unfold g at h'
    rw [e] at h'
    have hn := G_neg_coord (d := d) (L := L) t μ β 0 (line m)
    have e' : Function.update (line m : Torus d L) 0 (-(line m : Torus d L) 0) = line (-m) := by
      rw [line_eq, line_eq, Function.update_self, Function.update_idem]
    rw [e'] at hn
    rwa [hn] at h'

theorem g_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i + j < L + 3) :
    g d L t μ β i * g d L t μ β j ≤ g d L t μ β (i + j) := by
  have h₁ := corr_mul_le (fun _ : Torus d L => -μ) hb.le (weight_nonneg ht) (weight_diag t)
    (x := 0) (y := line ((i + j : ℕ) : ZMod (L + 3))) (u := line (i : ZMod (L + 3)))
    (by have := line_ne (d := d) (L := L) (i := 0) (j := i + j) (by omega) h (by omega)
        rwa [line_zero] at this)
    (line_ne (by omega) h (by omega))
  have e : corr (torusWeights t) (fun _ : Torus d L => -μ) β (line (i : ZMod (L + 3)))
      (line ((i + j : ℕ) : ZMod (L + 3))) = g d L t μ β j := by
    rw [corr_eq_G]
    unfold g
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [line, hk]
  rw [e] at h₁
  exact h₁

theorem g_pow {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ (L + 3) / 2) (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 1 ≤ m → m ≤ k * j → m ≤ (L + 3) / 2 → g d L t μ β j ^ k ≤ g d L t μ β m := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro m _ h₂ _
    rw [pow_one]
    exact g_antitone ht hb (by omega) hJ
  | succ k hk ih =>
    intro m h₁ h₂ h₃
    have hg := g_pos (d := d) (L := L) (μ := μ) ht hb j
    by_cases h : m ≤ k * j
    · refine le_trans ?_ (ih m h₁ h h₃)
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_pos hg k).le
        ((g_le_half ht hb hj (by omega)).trans (by norm_num))
    · rw [not_le] at h
      have hkj : j ≤ k * j := Nat.le_mul_of_pos_left j (by omega)
      have h₄ : (k + 1) * j = k * j + j := by ring
      have h₅ := ih (m - j) (by omega) (by omega) (by omega)
      have h₆ := g_mul (d := d) (L := L) (μ := μ) ht hb (i := m - j) (j := j) (by omega) hj (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h₆
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right h₅ hg.le).trans h₆

end

end Bec.TorusCorr

#print axioms Bec.TorusCorr.g_pow
#print axioms Bec.TorusCorr.G_le_line
#print axioms Bec.TorusCorr.gs_le
