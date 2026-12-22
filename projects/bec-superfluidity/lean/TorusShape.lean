import TorusGeom

/-! A positive average and a convolution bound give a pointwise lower bound on the torus.
This file is only about real functions. -/

noncomputable section

open scoped BigOperators
open Challenge

namespace Bec.TorusShape

open TorusGeom

variable {d L : ℕ}

/-- Even in every coordinate, and nonincreasing in the distance along every coordinate. -/
structure Shape (g : Torus d L → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ g r
  even : ∀ i r, g (Function.update r i (-r i)) = g r
  anti : ∀ i r (j k : ℕ), j ≤ k → k ≤ (L + 3) / 2 →
    g (Function.update r i (k : ZMod (L + 3))) ≤ g (Function.update r i (j : ZMod (L + 3)))

/-- The distance of a residue from zero. -/
def ab (a : ZMod (L + 3)) : ℕ := min a.val (L + 3 - a.val)

theorem ab_le (a : ZMod (L + 3)) : ab a ≤ (L + 3) / 2 := by
  have := val_lt a
  unfold ab
  omega

theorem ab_cast {j : ℕ} (h : j ≤ (L + 3) / 2) : ab (j : ZMod (L + 3)) = j := by
  unfold ab
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

theorem ab_cases (a : ZMod (L + 3)) : a = (ab a : ZMod (L + 3)) ∨ a = -(ab a : ZMod (L + 3)) := by
  have hv := val_lt a
  unfold ab
  rcases le_total a.val (L + 3 - a.val) with h | h
  · left
    rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

variable {g : Torus d L → ℝ} (hg : Shape g)
include hg

theorem Shape.abs (i : Fin (d + 1)) (r : Torus d L) (a : ZMod (L + 3)) :
    g (Function.update r i a) = g (Function.update r i (ab a : ZMod (L + 3))) := by
  rcases ab_cases a with h | h
  · rw [← h]
  · have := hg.even i (Function.update r i a)
    rw [Function.update_self, Function.update_idem] at this
    rw [← this, neg_eq_iff_eq_neg.mpr h]

/-- The function decreases when every coordinate moves away from zero. -/
theorem Shape.mono {r s : Torus d L} (h : ∀ i, ab (s i) ≤ ab (r i)) : g r ≤ g s := by
  have key (t : Finset (Fin (d + 1))) : g r ≤ g fun k => if k ∈ t then s k else r k := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      refine ih.trans ?_
      set z : Torus d L := fun k => if k ∈ t then s k else r k
      have e₁ : z = Function.update z a (r a) := by
        have : z a = r a := if_neg ha
        rw [← this, Function.update_eq_self]
      have e₂ : (fun k => if k ∈ insert a t then s k else r k) = Function.update z a (s a) := by
        funext k
        by_cases hk : k = a
        · subst hk
          simp
        · simp [z, hk]
      rw [e₂]
      conv_lhs => rw [e₁]
      rw [hg.abs a z (r a), hg.abs a z (s a)]
      exact hg.anti a z _ _ (h a) (ab_le _)
  have := key Finset.univ
  simpa using this

omit hg in
/-- The point with equal coordinates `j`. -/
def corner (d L j : ℕ) : Torus d L := fun _ => (j : ZMod (L + 3))

theorem Shape.corner_le {j : ℕ} (hj : j ≤ (L + 3) / 2) {r : Torus d L} (h : ∀ i, ab (r i) ≤ j) :
    g (corner d L j) ≤ g r := hg.mono fun i => (h i).trans (ab_cast hj).ge

theorem Shape.le_corner {j : ℕ} (hj : j ≤ (L + 3) / 2) {r : Torus d L} (h : ∀ i, j ≤ ab (r i)) :
    g r ≤ g (corner d L j) := hg.mono fun i => (ab_cast hj).le.trans (h i)

/-! ### Counting slabs -/

omit hg in
theorem card_near (j : ℕ) :
    ((Finset.univ.filter fun a : ZMod (L + 3) => ab a < j).card : ℝ) ≤ 2 * j := by
  have hs : (Finset.univ.filter fun a : ZMod (L + 3) => ab a < j) ⊆
      (Finset.range j).image (fun k : ℕ => (k : ZMod (L + 3))) ∪
        (Finset.range j).image (fun k : ℕ => -(k : ZMod (L + 3))) := by
    intro a ha
    have ha' : ab a < j := (Finset.mem_filter.mp ha).2
    rcases ab_cases a with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab a, Finset.mem_range.mpr ha', h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab a, Finset.mem_range.mpr ha', h.symm⟩)
  have h₁ := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h₂ : ((Finset.range j).image (fun k : ℕ => (k : ZMod (L + 3)))).card ≤ j :=
    Finset.card_image_le.trans (Finset.card_range j).le
  have h₃ : ((Finset.range j).image (fun k : ℕ => -(k : ZMod (L + 3)))).card ≤ j :=
    Finset.card_image_le.trans (Finset.card_range j).le
  have : (Finset.univ.filter fun a : ZMod (L + 3) => ab a < j).card ≤ 2 * j := by omega
  exact_mod_cast this

omit hg in
/-- The number of sites. -/
def vol (d L : ℕ) : ℝ := Fintype.card (Torus d L)

omit hg in
theorem vol_eq (d L : ℕ) : vol d L = ((L : ℝ) + 3) ^ (d + 1) := by
  unfold vol
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

omit hg in
theorem vol_pos (d L : ℕ) : 0 < vol d L := by rw [vol_eq]; positivity

omit hg in
theorem slab (i : Fin (d + 1)) (j : ℕ) :
    ((L : ℝ) + 3) * ∑ r : Torus d L, (if ab (r i) < j then 1 else 0 : ℝ) ≤ 2 * j * vol d L := by
  classical
  let f : ZMod (L + 3) → ℝ := fun a => if ab a < j then 1 else 0
  have h₁ (c : ZMod (L + 3)) : ∑ r : Torus d L, f (r i + c) = ∑ r : Torus d L, f (r i) := by
    refine (Finset.sum_congr rfl fun r _ => ?_).trans
      (Equiv.sum_comp (Equiv.addRight (Pi.single i c : Torus d L)) fun r => f (r i))
    simp
  have h₂ (r : Torus d L) : ∑ c, f (r i + c) = ∑ c, f c := Equiv.sum_comp (Equiv.addLeft (r i)) f
  have h₃ : ∑ _c : ZMod (L + 3), ∑ r : Torus d L, f (r i) = ∑ _r : Torus d L, ∑ c, f c := by
    rw [← Finset.sum_congr rfl fun c _ => h₁ c, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => h₂ r
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    nsmul_eq_mul] at h₃
  have h₄ : ∑ c, f c = ((Finset.univ.filter fun a : ZMod (L + 3) => ab a < j).card : ℝ) := by
    simp [f, Finset.sum_ite]
  have h₅ := card_near (L := L) j
  push_cast at h₃
  change ((L : ℝ) + 3) * ∑ r : Torus d L, f (r i) ≤ _
  rw [h₃, h₄, mul_comm]
  exact mul_le_mul_of_nonneg_right h₅ (vol_pos d L).le

/-! ### The first lower bound -/

theorem Shape.first {R ν : ℝ} (hR : ∀ r, g r ≤ R) (hν : ν * vol d L ≤ ∑ r, g r) {j : ℕ}
    (hj : j ≤ (L + 3) / 2) (hs : 4 * R * (d + 1) * j ≤ ν * ((L : ℝ) + 3)) : ν / 2 ≤ g (corner d L j) := by
  have hR₀ : 0 ≤ R := (hg.nonneg 0).trans (hR 0)
  have hV := vol_pos d L
  have hL : (0 : ℝ) < (L : ℝ) + 3 := by positivity
  have h₁ (r : Torus d L) : g r ≤ g (corner d L j) +
      ∑ i, R * (if ab (r i) < j then 1 else 0 : ℝ) := by
    by_cases h : ∀ i, j ≤ ab (r i)
    · have a := hg.le_corner hj h
      have : 0 ≤ ∑ i, R * (if ab (r i) < j then 1 else 0 : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg hR₀ (by split_ifs <;> norm_num)
      linarith
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      have a : R * (if ab (r i) < j then 1 else 0 : ℝ) ≤
          ∑ i, R * (if ab (r i) < j then 1 else 0 : ℝ) :=
        Finset.single_le_sum (f := fun i => R * (if ab (r i) < j then 1 else 0 : ℝ))
          (fun i _ => mul_nonneg hR₀ (by split_ifs <;> norm_num)) (Finset.mem_univ i)
      rw [if_pos hi, mul_one] at a
      linarith [hR r, hg.nonneg (corner d L j)]
  have h₂ := hν.trans (Finset.sum_le_sum fun r _ => h₁ r)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at h₂
  have h₃ : ∑ i : Fin (d + 1), ∑ r : Torus d L, R * (if ab (r i) < j then 1 else 0 : ℝ) ≤
      ∑ _i : Fin (d + 1), R * (2 * j * vol d L / ((L : ℝ) + 3)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hR₀
    rw [le_div_iff₀ hL, mul_comm]
    exact slab i j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₃
  have h₄ : (((d + 1 : ℕ) : ℝ)) * (R * (2 * j * vol d L / ((L : ℝ) + 3))) ≤ ν / 2 * vol d L := by
    have e : (((d + 1 : ℕ) : ℝ)) * (R * (2 * j * vol d L / ((L : ℝ) + 3))) =
        (4 * R * (d + 1) * j) / ((L : ℝ) + 3) * (vol d L / 2) := by
      push_cast
      field_simp
      ring
    rw [e]
    have := (div_le_iff₀ hL).mpr hs
    have := mul_le_mul_of_nonneg_right this (half_pos hV).le
    linarith
  have h₅ : ν * vol d L ≤ vol d L * g (corner d L j) + ν / 2 * vol d L := by
    have e : (Fintype.card (Torus d L) : ℝ) = vol d L := rfl
    rw [e] at h₂
    linarith
  have h₆ : ν / 2 * vol d L ≤ g (corner d L j) * vol d L := by linarith
  exact le_of_mul_le_mul_right h₆ hV

/-! ### One step along the diagonal -/

theorem Shape.step {j₀ j h : ℕ} (h₀ : 2 * h ≤ j₀) (hj₀ : j₀ ≤ (L + 3) / 2) (hj : h ≤ j)
    (hJ : j + h ≤ (L + 3) / 2) :
    ((h : ℝ) + 1) ^ (d + 1) * (g (corner d L j₀) * g (corner d L j)) ≤
      ∑ u, g u * g (corner d L (j + h) - u) := by
  classical
  let φ : (Fin (d + 1) → Fin (h + 1)) → Torus d L := fun k i => ((h + (k i).1 : ℕ) : ZMod (L + 3))
  have hφ : Function.Injective φ := by
    intro k k' e
    funext i
    have h₁ := congrArg ZMod.val (congrFun e i)
    have a := (k i).2
    have b := (k' i).2
    change ((h + (k i).1 : ℕ) : ZMod (L + 3)).val = ((h + (k' i).1 : ℕ) : ZMod (L + 3)).val at h₁
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h₁
    exact Fin.ext (by omega)
  have hle (k : Fin (d + 1) → Fin (h + 1)) : g (corner d L j₀) * g (corner d L j) ≤
      g (φ k) * g (corner d L (j + h) - φ k) := by
    refine mul_le_mul (hg.corner_le hj₀ fun i => ?_) (hg.corner_le (by omega) fun i => ?_)
      (hg.nonneg _) (hg.nonneg _)
    · have a := (k i).2
      change ab ((h + (k i).1 : ℕ) : ZMod (L + 3)) ≤ _
      rw [ab_cast (by omega)]
      omega
    · have a := (k i).2
      have e : (corner d L (j + h) - φ k) i = ((j - (k i).1 : ℕ) : ZMod (L + 3)) := by
        change ((j + h : ℕ) : ZMod (L + 3)) - ((h + (k i).1 : ℕ) : ZMod (L + 3)) = _
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e, ab_cast (by omega)]
      omega
  calc _ = ∑ _k : Fin (d + 1) → Fin (h + 1), g (corner d L j₀) * g (corner d L j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ ∑ k, g (φ k) * g (corner d L (j + h) - φ k) := Finset.sum_le_sum fun k _ => hle k
    _ = ∑ u ∈ Finset.univ.image φ, g u * g (corner d L (j + h) - u) :=
        (Finset.sum_image (f := fun u => g u * g (corner d L (j + h) - u)) fun _ _ _ _ e => hφ e).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
        mul_nonneg (hg.nonneg _) (hg.nonneg _)

theorem Shape.climb {j₀ h : ℕ} (h₀ : 2 * h ≤ j₀) (hj₀ : j₀ ≤ (L + 3) / 2) {κ q C ε a : ℝ}
    (hκ : 0 < κ) (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 < C) (hfirst : κ ≤ g (corner d L j₀))
    (ha : a * vol d L ≤ ((h : ℝ) + 1) ^ (d + 1)) (ha₀ : 0 < a) (hqa : 2 * C * q ≤ a * κ) {m : ℕ}
    (hε : 2 * ε ≤ a * κ * (κ * q ^ m))
    (hconv : ∀ s, ∑ u, g u * g (s - u) ≤ vol d L * (C * g s + ε)) {i : ℕ} (him : i ≤ m) {j : ℕ}
    (hj : j ≤ (L + 3) / 2) (hji : j ≤ j₀ + i * h) : κ * q ^ i ≤ g (corner d L j) := by
  have hV := vol_pos d L
  induction i generalizing j with
  | zero =>
    rw [pow_zero, mul_one]
    refine hfirst.trans (hg.corner_le hj₀ fun k => ?_)
    change ab (j : ZMod (L + 3)) ≤ _
    rw [ab_cast hj]
    omega
  | succ i ih =>
    by_cases hc : j ≤ j₀ + i * h
    · refine le_trans ?_ (ih (by omega) hj hc)
      rw [pow_succ]
      have : 0 < κ * q ^ i := by positivity
      nlinarith
    · have hji' : j ≤ j₀ + i * h + h := by rw [add_mul, one_mul] at hji; omega
      have hh : h ≤ j - h := by omega
      have h₁ := hg.step h₀ hj₀ hh (by omega : j - h + h ≤ (L + 3) / 2)
      rw [Nat.sub_add_cancel (by omega)] at h₁
      have h₂ := h₁.trans (hconv _)
      have h₃ := ih (by omega) (j := j - h) (by omega) (by omega)
      have h₄ : a * vol d L * (κ * (κ * q ^ i)) ≤ vol d L * (C * g (corner d L j) + ε) := by
        refine le_trans ?_ h₂
        exact mul_le_mul ha (mul_le_mul hfirst h₃ (by positivity) (hκ.le.trans hfirst)) (by positivity)
          (by positivity)
      have h₅ : a * κ * (κ * q ^ i) ≤ C * g (corner d L j) + ε := by
        refine le_of_mul_le_mul_left ?_ hV
        linarith
      have h₆ : q ^ m ≤ q ^ i := pow_le_pow_of_le_one hq.le hq₁ (by omega)
      have h₇ : a * κ * (κ * q ^ m) ≤ a * κ * (κ * q ^ i) := by gcongr
      have h₈ : 2 * C * q * (κ * q ^ i) ≤ a * κ * (κ * q ^ i) :=
        mul_le_mul_of_nonneg_right hqa (by positivity)
      have h₉ : C * (κ * q ^ (i + 1)) ≤ C * g (corner d L j) := by
        rw [pow_succ]
        nlinarith
      exact le_of_mul_le_mul_left h₉ hC

omit hg in
/-- A positive average and a convolution bound give a pointwise lower bound. -/
theorem lower_bound (d : ℕ) {ν R C : ℝ} (hν : 0 < ν) (hνR : ν ≤ R) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ g : Torus d L → ℝ, Shape g →
      (∀ r, g r ≤ R) → ν * vol d L ≤ ∑ r, g r →
      (∀ s, ∑ u, g u * g (s - u) ≤ vol d L * (C * g s + ε)) → ∀ s, κ ≤ g s := by
  have hR : 0 < R := hν.trans_le hνR
  set D : ℝ := (d : ℝ) + 1 with hD
  have hD₁ : 1 ≤ D := by rw [hD]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set e : ℝ := ν / (4 * R * D) with he
  have he₀ : 0 < e := by positivity
  have he₁ : e ≤ 1 / 4 := by
    rw [he, div_le_iff₀ (by positivity)]
    nlinarith
  set a : ℝ := (e / 4) ^ (d + 1) with ha
  have ha₀ : 0 < a := by positivity
  set κ : ℝ := ν / 2 with hκ
  have hκ₀ : 0 < κ := by positivity
  set q : ℝ := min 1 (a * κ / (2 * C)) with hq
  have hq₀ : 0 < q := lt_min one_pos (by positivity)
  set m : ℕ := ⌈2 / e⌉₊ with hm
  refine ⟨κ * q ^ m, by positivity, a * κ * (κ * q ^ m) / 2, by positivity, ⌈4 / e⌉₊,
    fun L hL g hg hgR hsum hconv s => ?_⟩
  set x : ℝ := e * ((L : ℝ) + 3) with hx
  have hx₄ : 4 ≤ x := by
    have h₁ : 4 / e ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    rw [div_le_iff₀ he₀] at h₁
    rw [hx]
    nlinarith
  have hx₀ : 0 ≤ x := by linarith
  set j₀ : ℕ := ⌊x⌋₊ with hj₀
  have hj₁ : (j₀ : ℝ) ≤ x := Nat.floor_le hx₀
  have hj₂ : x < j₀ + 1 := Nat.lt_floor_add_one x
  set h : ℕ := j₀ / 2 with hh
  have hh₁ : 2 * h ≤ j₀ := by omega
  have hh₂ : (x - 2) / 2 ≤ h := by
    have : j₀ ≤ 2 * h + 1 := by omega
    have : (j₀ : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
    linarith
  have hh₃ : x / 4 ≤ h := by linarith
  have hJ : j₀ ≤ (L + 3) / 2 := by
    have h₁ : (j₀ : ℝ) ≤ ((L : ℝ) + 3) / 4 := by
      refine hj₁.trans ?_
      rw [hx]
      have : (0 : ℝ) ≤ (L : ℝ) + 3 := by positivity
      nlinarith
    have h₂ : ((4 * j₀ : ℕ) : ℝ) ≤ ((L + 3 : ℕ) : ℝ) := by push_cast; linarith
    have h₃ : 4 * j₀ ≤ L + 3 := by exact_mod_cast h₂
    omega
  have hfirst : κ ≤ g (corner d L j₀) := by
    refine hg.first hgR hsum hJ ?_
    have e₁ : 4 * R * (d + 1) * x = ν * ((L : ℝ) + 3) := by
      rw [hx, he, ← hD]
      field_simp
    rw [← e₁]
    exact mul_le_mul_of_nonneg_left hj₁ (by positivity)
  have hbox : a * vol d L ≤ ((h : ℝ) + 1) ^ (d + 1) := by
    rw [vol_eq, ha, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : e / 4 * ((L : ℝ) + 3) = x / 4 := by rw [hx]; ring
    linarith
  have hqa : 2 * C * q ≤ a * κ := by
    have : q ≤ a * κ / (2 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hreach : (L + 3) / 2 ≤ j₀ + m * h := by
    have h₁ : 2 / e ≤ m := Nat.le_ceil _
    have h₂ : ((L : ℝ) + 3) / 2 ≤ m * h := by
      calc ((L : ℝ) + 3) / 2 = 2 / e * (x / 4) := by rw [hx]; field_simp; ring
        _ ≤ m * h := mul_le_mul h₁ hh₃ (by positivity) (by positivity)
    have h₃ : (((L + 3) / 2 : ℕ) : ℝ) ≤ ((m * h : ℕ) : ℝ) := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      exact h₂
    have h₄ : (L + 3) / 2 ≤ m * h := by exact_mod_cast h₃
    omega
  have hend := hg.climb hh₁ hJ hκ₀ hq₀ (min_le_left _ _) hC hfirst hbox ha₀ hqa (m := m)
    (by linarith) hconv le_rfl le_rfl hreach
  exact hend.trans (hg.corner_le le_rfl fun i => ab_le _)

end Bec.TorusShape

#print axioms Bec.TorusShape.lower_bound
