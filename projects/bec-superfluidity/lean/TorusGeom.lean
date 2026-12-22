import MirrorMain

/-! Symmetries, reflections and connectedness of the torus weights. -/

noncomputable section

open scoped BigOperators
open Challenge

namespace Bec.TorusGeom

variable {d L : ℕ}

instance : Fact (1 < L + 3) := ⟨by omega⟩

/-! ### Arithmetic of residues -/

theorem cast_top : ((L + 2 : ℕ) : ZMod (L + 3)) = -1 := by
  have h : ((L + 3 : ℕ) : ZMod (L + 3)) = 0 := ZMod.natCast_self _
  have h' : ((L + 3 : ℕ) : ZMod (L + 3)) = ((L + 2 : ℕ) : ZMod (L + 3)) + 1 := by
    push_cast
    ring
  rw [h'] at h
  exact eq_neg_of_add_eq_zero_left h

theorem val_lt (a : ZMod (L + 3)) : a.val < L + 3 := ZMod.val_lt a

theorem val_neg_sub_one (a : ZMod (L + 3)) : (-a - 1).val = L + 2 - a.val := by
  have h := val_lt a
  have e : -a - 1 = ((L + 2 - a.val : ℕ) : ZMod (L + 3)) := by
    rw [Nat.cast_sub (by omega), cast_top, ZMod.natCast_zmod_val]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem val_sub_one (a : ZMod (L + 3)) :
    (a - 1).val = if a.val = 0 then L + 2 else a.val - 1 := by
  have h := val_lt a
  split_ifs with h₀
  · have : a = 0 := (ZMod.val_eq_zero a).mp h₀
    rw [this, zero_sub, ← cast_top, ZMod.val_natCast_of_lt (by omega)]
  · have e : a - 1 = ((a.val - 1 : ℕ) : ZMod (L + 3)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e, ZMod.val_natCast_of_lt (by omega)]

/-! ### Weights -/

/-- Nearest neighbours on the torus. -/
def Adj (x y : Torus d L) : Prop := ∃ i, x = y + direction i ∨ y = x + direction i

theorem weight_pos {t : ℝ} {x y : Torus d L} (h : Adj x y) : torusWeights t x y = t := if_pos h
theorem weight_zero {t : ℝ} {x y : Torus d L} (h : ¬Adj x y) : torusWeights t x y = 0 := if_neg h

theorem Adj.symm {x y : Torus d L} (h : Adj x y) : Adj y x := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.symm⟩

theorem direction_ne (i : Fin (d + 1)) : (direction i : Torus d L) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [direction] at this

theorem not_adj_self (x : Torus d L) : ¬Adj x x := by
  rintro ⟨i, h | h⟩ <;> exact direction_ne i (by simpa using h.symm)

theorem weight_congr {t : ℝ} {x y x' y' : Torus d L} (h : Adj x y ↔ Adj x' y') :
    torusWeights t x y = torusWeights t x' y' := by
  by_cases hA : Adj x y
  · rw [weight_pos hA, weight_pos (h.mp hA)]
  · rw [weight_zero hA, weight_zero (fun h' => hA (h.mpr h'))]

theorem weight_symm (t : ℝ) (x y : Torus d L) : torusWeights t x y = torusWeights t y x :=
  weight_congr ⟨Adj.symm, Adj.symm⟩

theorem weight_diag (t : ℝ) (x : Torus d L) : torusWeights t x x = 0 := weight_zero (not_adj_self x)

theorem weight_nonneg {t : ℝ} (ht : 0 < t) (x y : Torus d L) : 0 ≤ torusWeights t x y := by
  unfold torusWeights
  split_ifs
  · exact ht.le
  · exact le_rfl

theorem adj_of_ne {t : ℝ} {x y : Torus d L} (h : torusWeights t x y ≠ 0) : Adj x y := by
  by_contra hn
  exact h (weight_zero hn)

theorem weight_add (t : ℝ) (c x y : Torus d L) :
    torusWeights t (x + c) (y + c) = torusWeights t x y := by
  refine weight_congr (exists_congr fun i => ?_)
  rw [add_right_comm y c, add_right_comm x c, add_left_inj, add_left_inj]

/-! ### Reflections of one coordinate -/

def flipC (i : Fin (d + 1)) (m : ZMod (L + 3)) (z : Torus d L) : Torus d L :=
  Function.update z i (m - z i)

theorem refl_refl (i : Fin (d + 1)) (m : ZMod (L + 3)) (z : Torus d L) :
    flipC i m (flipC i m z) = z := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flipC]
  · simp [flipC, h]

theorem adj_refl {i : Fin (d + 1)} {m : ZMod (L + 3)} {x y : Torus d L} (h : Adj x y) :
    Adj (flipC i m x) (flipC i m y) := by
  have key : ∀ (k : Fin (d + 1)) (x y : Torus d L), x = y + direction k →
      Adj (flipC i m x) (flipC i m y) := by
    rintro k x y rfl
    by_cases hk : k = i
    · subst k
      refine ⟨i, Or.inr ?_⟩
      funext l
      by_cases hl : l = i
      · subst l
        simp [flipC, direction]
        ring
      · simp [flipC, direction, hl]
    · refine ⟨k, Or.inl ?_⟩
      funext l
      by_cases hl : l = i
      · subst l
        simp [flipC, direction, Ne.symm hk]
      · simp [flipC, direction, hl]
  obtain ⟨k, h | h⟩ := h
  · exact key k x y h
  · exact (key k y x h).symm

theorem weight_refl (t : ℝ) (i : Fin (d + 1)) (m : ZMod (L + 3)) (x y : Torus d L) :
    torusWeights t (flipC i m x) (flipC i m y) = torusWeights t x y := by
  refine weight_congr ⟨fun h => ?_, adj_refl⟩
  have := adj_refl (i := i) (m := m) h
  rwa [refl_refl, refl_refl] at this

/-- The reflection that exchanges the slices `c` and `c+1` of coordinate `i`. -/
def mirror (t μ : ℝ) (i : Fin (d + 1)) (c : ZMod (L + 3)) :
    Reflect.Mirror (X := Torus d L) (torusWeights t) (fun _ => -μ) where
  θ := flipC i (2 * c + 1)
  A z := (c - z i).val < (L + 3) / 2
  invol := refl_refl i _
  weight := weight_refl t i _
  energy _ := rfl
  disjoint x hx := by
    have e : c - flipC i (2 * c + 1) x i = -(c - x i) - 1 := by simp [flipC]; ring
    rw [e, val_neg_sub_one]
    have := val_lt (c - x i)
    omega
  cover x := by
    have e : c - flipC i (2 * c + 1) x i = -(c - x i) - 1 := by simp [flipC]; ring
    rw [e, val_neg_sub_one]
    have h := val_lt (c - x i)
    by_cases h₁ : (c - x i).val < (L + 3) / 2
    · exact Or.inl h₁
    by_cases h₂ : L + 2 - (c - x i).val < (L + 3) / 2
    · exact Or.inr (Or.inl h₂)
    refine Or.inr (Or.inr ?_)
    have h₃ : (-(c - x i) - 1).val = (c - x i).val := by
      rw [val_neg_sub_one]
      omega
    have h₄ := ZMod.val_injective _ h₃
    funext k
    by_cases hk : k = i
    · subst k
      simp only [flipC, Function.update_self]
      linear_combination -h₄
    · simp [flipC, hk]
  bridge x y hx hy hw := by
    have e (z : Torus d L) : c - flipC i (2 * c + 1) z i = -(c - z i) - 1 := by simp [flipC]; ring
    rw [e, val_neg_sub_one] at hy
    have hyv := val_lt (c - y i)
    have finish (hv : (c - y i).val = L + 2 - (c - x i).val) (ho : ∀ k, k ≠ i → y k = x k) :
        y = flipC i (2 * c + 1) x := by
      rw [← val_neg_sub_one] at hv
      have h₄ := ZMod.val_injective _ hv
      funext k
      by_cases hk : k = i
      · subst k
        simp only [flipC, Function.update_self]
        linear_combination -h₄
      · simp [flipC, hk, ho k hk]
    obtain ⟨k, h | h⟩ := adj_of_ne hw
    · by_cases hk : k = i
      · subst k
        have h₁ : c - x i = (c - y i) - 1 := by rw [h]; simp [direction]; ring
        have h₂ := val_sub_one (c - y i)
        rw [← h₁] at h₂
        refine finish ?_ fun l hl => by rw [h]; simp [direction, hl]
        split_ifs at h₂ <;> omega
      · have h₁ : c - x i = c - y i := by rw [h]; simp [direction, Ne.symm hk]
        rw [h₁] at hx
        omega
    · by_cases hk : k = i
      · subst k
        have h₁ : c - y i = (c - x i) - 1 := by rw [h]; simp [direction]; ring
        have h₂ := val_sub_one (c - x i)
        rw [← h₁] at h₂
        refine finish ?_ fun l hl => by rw [h]; simp [direction, hl]
        split_ifs at h₂ <;> omega
      · have h₁ : c - x i = c - y i := by rw [h]; simp [direction, Ne.symm hk]
        rw [h₁] at hx
        omega

/-! ### Connectedness -/

theorem connected {t : ℝ} (ht : 0 < t) (x y : Torus d L) :
    Relation.ReflTransGen (fun a b => 0 < torusWeights t a b) x y := by
  have step (z : Torus d L) (i : Fin (d + 1)) (k : ℕ) :
      Relation.ReflTransGen (fun a b => 0 < torusWeights t a b) z (z + k • direction i) := by
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ?_
      rw [weight_pos ⟨i, Or.inr (by rw [succ_nsmul, add_assoc])⟩]
      exact ht
  have all (s : Finset (Fin (d + 1))) (c : Torus d L) :
      Relation.ReflTransGen (fun a b => 0 < torusWeights t a b) x
        (x + ∑ i ∈ s, (c i).val • direction i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Relation.ReflTransGen.refl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm (_ • _), ← add_assoc]
      exact ih.trans (step _ a _)
  have h := all Finset.univ (y - x)
  have e : x + ∑ i, ((y - x) i).val • (direction i : Torus d L) = y := by
    funext k
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [direction]
    · intro i _ hi
      simp [direction, Ne.symm hi]
    · simp
  rwa [e] at h

end Bec.TorusGeom

#print axioms Bec.TorusGeom.mirror
#print axioms Bec.TorusGeom.connected
