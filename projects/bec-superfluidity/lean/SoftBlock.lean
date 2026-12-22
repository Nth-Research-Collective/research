import SoftOps
import Cone

/-! Blocks of ladder operators between sectors of fixed total particle number. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] (hard : X → Bool)

def ok (p : Occ X) : Prop := ∀ x, hard x = true → p x ≤ 1
def num (p : Occ X) : ℕ := ∑ x, p x

def good (p : Occ2 X) : Prop := ok hard p.1 ∧ ok hard p.2
def num2 (p : Occ2 X) : ℕ := num p.1 + num p.2

variable {hard}

/-- The occupations of a two-copy state. -/
def occ {M : ℕ} (p : Sector₂ hard M) : Occ2 X := (p.1.1.1, p.1.2.1)

theorem occ_injective {M : ℕ} : Function.Injective (occ : Sector₂ hard M → Occ2 X) := by
  intro p q h
  have h₁ := (Prod.ext_iff.mp h).1
  have h₂ := (Prod.ext_iff.mp h).2
  exact Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

theorem occ_good {M : ℕ} (p : Sector₂ hard M) : good hard (occ p) := ⟨p.1.1.2, p.1.2.2⟩

theorem occ_num {M : ℕ} (p : Sector₂ hard M) : num2 (occ p) = M := p.2

theorem exists_occ {M : ℕ} {ω : Occ2 X} (h : good hard ω) (hM : num2 ω = M) :
    ∃ p : Sector₂ hard M, occ p = ω := ⟨⟨(⟨ω.1, h.1⟩, ⟨ω.2, h.2⟩), hM⟩, rfl⟩

/-- `T` keeps the hard-core constraint and changes the total number by `k' - k`. -/
def Sh (hard : X → Bool) (T : Op2 X) (k k' : ℕ) : Prop :=
  ∀ p q, good hard q → ent T p q ≠ 0 → good hard p ∧ num2 p + k = num2 q + k'

omit [DecidableEq X] in
theorem exists_mid {A : Type} {S T : Op A} {p q : A} (h : ent (S * T) p q ≠ 0) :
    ∃ r, ent S p r ≠ 0 ∧ ent T r q ≠ 0 := by
  rw [ent_mul] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, left_ne_zero_of_mul hr, right_ne_zero_of_mul hr⟩

omit [DecidableEq X] in
theorem Sh.mul {S T : Op2 X} {k k' l l' : ℕ} (hS : Sh hard S k k') (hT : Sh hard T l l') :
    Sh hard (S * T) (k + l) (k' + l') := by
  intro p q hq h
  obtain ⟨r, h₁, h₂⟩ := exists_mid h
  obtain ⟨hr, e₂⟩ := hT r q hq h₂
  obtain ⟨hp, e₁⟩ := hS p r hr h₁
  exact ⟨hp, by omega⟩

omit [DecidableEq X] in
theorem Sh.add {S T : Op2 X} {k k' : ℕ} (hS : Sh hard S k k') (hT : Sh hard T k k') :
    Sh hard (S + T) k k' := by
  intro p q hq h
  by_cases h₁ : ent S p q = 0
  · refine hT p q hq fun h₂ => h ?_
    rw [ent_add, h₁, h₂, add_zero]
  · exact hS p q hq h₁

omit [DecidableEq X] in
theorem Sh.smul {T : Op2 X} {k k' : ℕ} (hT : Sh hard T k k') (c : ℂ) : Sh hard (c • T) k k' := by
  intro p q hq h
  rw [ent_smul] at h
  exact hT p q hq (right_ne_zero_of_mul h)

omit [DecidableEq X] in
theorem Sh.neg {T : Op2 X} {k k' : ℕ} (hT : Sh hard T k k') : Sh hard (-T) k k' := by
  intro p q hq h
  rw [ent_neg] at h
  exact hT p q hq (neg_ne_zero.mp h)

omit [DecidableEq X] in
theorem Sh.sub {S T : Op2 X} {k k' : ℕ} (hS : Sh hard S k k') (hT : Sh hard T k k') :
    Sh hard (S - T) k k' := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

omit [DecidableEq X] in
theorem Sh.zero (k k' : ℕ) : Sh hard (0 : Op2 X) k k' := fun _ _ _ h => absurd (ent_zero _ _) h

omit [DecidableEq X] in
theorem Sh.sum {ι : Type} (s : Finset ι) {T : ι → Op2 X} {k k' : ℕ}
    (h : ∀ i ∈ s, Sh hard (T i) k k') : Sh hard (∑ i ∈ s, T i) k k' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sh.zero k k'
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq X] in
theorem Sh.cancel {T : Op2 X} {k k' : ℕ} (hT : Sh hard T (k + 1) (k' + 1)) : Sh hard T k k' :=
  fun p q hq h => ⟨(hT p q hq h).1, by have := (hT p q hq h).2; omega⟩

/-- The block of `T` from the sector `M'` to the sector `M`. -/
def mat (hard : X → Bool) (M M' : ℕ) (T : Op2 X) : Matrix (Sector₂ hard M) (Sector₂ hard M') ℂ :=
  fun p q => ent T (occ p) (occ q)

theorem mat_add (M M' : ℕ) (S T : Op2 X) :
    mat hard M M' (S + T) = mat hard M M' S + mat hard M M' T := rfl
theorem mat_sub (M M' : ℕ) (S T : Op2 X) :
    mat hard M M' (S - T) = mat hard M M' S - mat hard M M' T := rfl
theorem mat_neg (M M' : ℕ) (T : Op2 X) : mat hard M M' (-T) = -mat hard M M' T := rfl
theorem mat_smul (M M' : ℕ) (c : ℂ) (T : Op2 X) :
    mat hard M M' (c • T) = c • mat hard M M' T := rfl
theorem mat_zero (M M' : ℕ) : mat hard M M' (0 : Op2 X) = 0 := rfl

theorem mat_sum {ι : Type} (s : Finset ι) (M M' : ℕ) (T : ι → Op2 X) :
    mat hard M M' (∑ i ∈ s, T i) = ∑ i ∈ s, mat hard M M' (T i) := by
  ext p q
  rw [Matrix.sum_apply]
  exact ent_sum s T _ _

theorem mat_one (M : ℕ) : mat hard M M (1 : Op2 X) = 1 := by
  ext p q
  rw [mat, ent_one, Matrix.one_apply]
  exact if_congr occ_injective.eq_iff rfl rfl

/-- Blocks multiply when the right factor maps into the middle sector. -/
theorem mat_mul {K M M' : ℕ} (S : Op2 X) {T : Op2 X} {k k' : ℕ} (hT : Sh hard T k k')
    (h : M + k = M' + k') : mat hard K M S * mat hard M M' T = mat hard K M' (S * T) := by
  ext p q
  rw [Matrix.mul_apply, mat, ent_mul]
  let f : Occ2 X → ℂ := fun r => ent S (occ p) r * ent T r (occ q)
  let e : Finset (Occ2 X) := Finset.univ.image (occ : Sector₂ hard M → Occ2 X)
  have h₁ : ∑ r : Sector₂ hard M, f (occ r) = ∑ r ∈ e, f r :=
    (Finset.sum_image fun _ _ _ _ hr => occ_injective hr).symm
  have h₂ : ∑ r ∈ (act T (occ q)).support, f r = ∑ r ∈ e, f r := by
    refine Finset.sum_subset (fun r hr => ?_) fun r _ hr => ?_
    · have hr' : ent T r (occ q) ≠ 0 := Finsupp.mem_support_iff.mp hr
      obtain ⟨hg, hn⟩ := hT r (occ q) (occ_good q) hr'
      rw [occ_num] at hn
      obtain ⟨p', hp'⟩ := exists_occ hg (M := M) (by omega)
      exact Finset.mem_image.mpr ⟨p', Finset.mem_univ _, hp'⟩
    · have hr' : ent T r (occ q) = 0 := Finsupp.notMem_support_iff.mp hr
      simp [f, hr']
  exact h₁.trans h₂.symm

/-- `S` is the adjoint of `T`. -/
def Adj (S T : Op2 X) : Prop := ∀ p q, ent S p q = star (ent T q p)

theorem mat_star {S T : Op2 X} (h : Adj S T) (M M' : ℕ) :
    (mat hard M' M T)ᴴ = mat hard M M' S := by
  ext p q
  exact (h _ _).symm

/-! ### Entries of the ladder operators -/

theorem ent_rai (x : X) (p q : Occ X) : ent (rai hard x) p q = ent (low hard x) q p := by
  rw [rai, low, ent_loc, ent_loc]
  by_cases h : p = Function.update q x (q x + 1)
  · have hx : p x = q x + 1 := by rw [h, Function.update_self]
    have hq : q = Function.update p x (p x - 1) := by
      rw [h]
      simp
    rw [if_pos h, if_pos hq, hx]
    cases hh : hard x
    · simp [raiC, lowC]
    · rcases Nat.mod_two_eq_zero_or_one (q x) with e | e
      · have : (q x + 1) % 2 = 1 := by omega
        simp [raiC, lowC, e, this]
      · have : ¬(q x + 1) % 2 = 1 := by omega
        simp [raiC, lowC, e, this]
  · rw [if_neg h]
    by_cases hq : q = Function.update p x (p x - 1)
    · rw [if_pos hq]
      have h0 : p x = 0 := by
        by_contra hne
        refine h ?_
        have hx : q x = p x - 1 := by rw [hq, Function.update_self]
        rw [hx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne), hq]
        simp
      simp [lowC, h0]
    · rw [if_neg hq]

theorem lowC_real (h : Bool) (n : ℕ) : star (lowC h n) = lowC h n := by
  cases h
  · simp [lowC]
  · by_cases e : n % 2 = 1 <;> simp [lowC, e]

theorem ent_low_real (x : X) (p q : Occ X) : star (ent (low hard x) p q) = ent (low hard x) p q := by
  rw [low, ent_loc]
  split_ifs
  · exact lowC_real _ _
  · exact star_zero _

theorem lowC_nonneg (h : Bool) (n : ℕ) : 0 ≤ lowC h n := by
  cases h
  · exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  · by_cases e : n % 2 = 1 <;> simp [lowC, e]

theorem ent_low_nonneg (x : X) (p q : Occ X) : 0 ≤ ent (low hard x) p q := by
  rw [low, ent_loc]
  split_ifs
  · exact lowC_nonneg _ _
  · exact le_rfl

theorem lowC_pos {h : Bool} {n : ℕ} (hn : lowC h n ≠ 0) : 0 < n := by
  rcases n with - | n
  · cases h <;> simp [lowC] at hn
  · omega

/-- A nonzero lowering element removes one particle at `x`. -/
theorem low_support {x : X} {p q : Occ X} (h : ent (low hard x) p q ≠ 0) :
    p = Function.update q x (q x - 1) ∧ lowC (hard x) (q x) ≠ 0 := by
  rw [low, ent_loc] at h
  split_ifs at h with hp
  · exact ⟨hp, h⟩
  · exact absurd rfl h

theorem num_update (q : Occ X) (x : X) (n : ℕ) : num (Function.update q x n) + q x = num q + n := by
  unfold num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ q (Finset.mem_univ x),
    Function.update_self]
  have : ∑ y ∈ Finset.univ.erase x, Function.update q x n y = ∑ y ∈ Finset.univ.erase x, q y :=
    Finset.sum_congr rfl fun y hy => Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
  omega

theorem low_sh {x : X} {p q : Occ X} (hq : ok hard q) (h : ent (low hard x) p q ≠ 0) :
    ok hard p ∧ num p + 1 = num q := by
  obtain ⟨hp, hc⟩ := low_support h
  have hpos := lowC_pos hc
  have hn := num_update q x (q x - 1)
  rw [← hp] at hn
  refine ⟨fun y hy => ?_, by omega⟩
  rw [hp]
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self]
    have := hq y hy
    omega
  · rw [Function.update_of_ne hyx]
    exact hq y hy

theorem rai_sh {x : X} {p q : Occ X} (hq : ok hard q) (h : ent (rai hard x) p q ≠ 0) :
    ok hard p ∧ num p = num q + 1 := by
  rw [ent_rai] at h
  obtain ⟨hq', hc⟩ := low_support h
  have hpos := lowC_pos hc
  have hn := num_update p x (p x - 1)
  rw [← hq'] at hn
  refine ⟨fun y hy => ?_, by omega⟩
  by_cases hyx : y = x
  · subst hyx
    have h₁ := hq y hy
    rw [hq', Function.update_self] at h₁
    simp only [lowC, hy, if_true] at hc
    have h₂ : p y % 2 = 1 := by
      by_contra h₂
      simp [h₂] at hc
    omega
  · have := hq y hy
    rwa [hq', Function.update_of_ne hyx] at this

/-- One-copy shift predicate. -/
def Sh1 (hard : X → Bool) (T : Op1 X) (k k' : ℕ) : Prop :=
  ∀ p q, ok hard q → ent T p q ≠ 0 → ok hard p ∧ num p + k = num q + k'

theorem Sh1.low (x : X) : Sh1 hard (low hard x) 1 0 := fun _ _ hq h =>
  ⟨(low_sh hq h).1, (low_sh hq h).2⟩
theorem Sh1.rai (x : X) : Sh1 hard (rai hard x) 0 1 := fun _ _ hq h =>
  ⟨(rai_sh hq h).1, (rai_sh hq h).2⟩
theorem Sh1.one : Sh1 hard (1 : Op1 X) 0 0 := by
  intro p q hq h
  rw [ent_one] at h
  split_ifs at h with e
  · rw [e]; exact ⟨hq, rfl⟩
  · exact absurd rfl h

omit [DecidableEq X] in
theorem Sh1.mul {S T : Op1 X} {k k' l l' : ℕ} (hS : Sh1 hard S k k') (hT : Sh1 hard T l l') :
    Sh1 hard (S * T) (k + l) (k' + l') := by
  intro p q hq h
  obtain ⟨r, h₁, h₂⟩ := exists_mid h
  obtain ⟨hr, e₂⟩ := hT r q hq h₂
  obtain ⟨hp, e₁⟩ := hS p r hr h₁
  exact ⟨hp, by omega⟩

omit [DecidableEq X] in
theorem Sh1.sub {S T : Op1 X} {k k' : ℕ} (hS : Sh1 hard S k k') (hT : Sh1 hard T k k') :
    Sh1 hard (S - T) k k' := by
  intro p q hq h
  by_cases h₁ : ent S p q = 0
  · refine hT p q hq fun h₂ => h ?_
    rw [ent_sub, h₁, h₂, sub_zero]
  · exact hS p q hq h₁

omit [DecidableEq X] in
theorem Sh1.cancel {T : Op1 X} {k k' : ℕ} (hT : Sh1 hard T (k + 1) (k' + 1)) : Sh1 hard T k k' :=
  fun p q hq h => ⟨(hT p q hq h).1, by have := (hT p q hq h).2; omega⟩

theorem Sh1.occu (x : X) : Sh1 hard (Soft.rai hard x * Soft.low hard x) 0 0 :=
  ((Sh1.rai x).mul (Sh1.low x)).cancel

omit [DecidableEq X] in
theorem Sh1.ten {S T : Op1 X} {k k' l l' : ℕ} (hS : Sh1 hard S k k') (hT : Sh1 hard T l l') :
    Sh hard (ten S T) (k + l) (k' + l') := by
  intro p q hq h
  rw [ent_ten] at h
  obtain ⟨h₁, e₁⟩ := hS p.1 q.1 hq.1 (left_ne_zero_of_mul h)
  obtain ⟨h₂, e₂⟩ := hT p.2 q.2 hq.2 (right_ne_zero_of_mul h)
  exact ⟨⟨h₁, h₂⟩, by unfold num2; omega⟩

/-! ### The Challenge blocks -/

theorem ann_eq (x : X) (p q : Config hard) : ann x p q = ent (low hard x) p.1 q.1 := by
  rw [low, ent_loc, ann]
  have key : q.1 = p.1 + Pi.single x 1 ↔ p.1 = Function.update q.1 x (q.1 x - 1) ∧ 0 < q.1 x := by
    constructor
    · intro h
      constructor
      · funext y
        by_cases hy : y = x
        · subst hy; simp [h]
        · simp [Function.update_of_ne hy, h, hy]
      · simp [h]
    · rintro ⟨h, hpos⟩
      funext y
      by_cases hy : y = x
      · subst hy; simp [h]; omega
      · simp [h, hy]
  by_cases h : q.1 = p.1 + Pi.single x 1
  · obtain ⟨h₁, h₂⟩ := key.mp h
    rw [if_pos h, if_pos h₁]
    cases hh : hard x
    · simp [lowC]
    · have : q.1 x = 1 := le_antisymm (q.2 x hh) h₂
      simp [lowC, this]
  · rw [if_neg h]
    split_ifs with h₁
    · have h0 : q.1 x = 0 := by
        by_contra hne
        exact h (key.mpr ⟨h₁, Nat.pos_of_ne_zero hne⟩)
      simp [lowC, h0]
    · rfl

theorem cre_eq (x : X) (p q : Config hard) : cre x p q = ent (rai hard x) p.1 q.1 := by
  rw [cre, ann_eq, ent_rai]

theorem ent_mul_low (S : Op1 X) (y : X) (p q : Occ X) : ent (S * low hard y) p q =
    lowC (hard y) (q y) * ent S p (Function.update q y (q y - 1)) := by
  rw [ent, low, act_mul_single (loc_single y _ _ q)]
  rfl

theorem hop_eq (x y : X) (p q : Config hard) :
    hop x y p q = ent (rai hard x * low hard y) p.1 q.1 := by
  have hr : ok hard (Function.update q.1 y (q.1 y - 1)) := by
    intro z hz
    by_cases h : z = y
    · subst h
      rw [Function.update_self]
      exact (Nat.sub_le _ _).trans (q.2 z hz)
    · rw [Function.update_of_ne h]
      exact q.2 z hz
  rw [hop, tsum_eq_single ⟨_, hr⟩, ent_mul_low, cre_eq, ann_eq, mul_comm]
  · congr 1
    rw [low, ent_loc, if_pos rfl]
  · intro r hne
    rw [ann_eq]
    have : ent (low hard y) r.1 q.1 = 0 := by
      by_contra h
      exact hne (Subtype.ext (low_support h).1)
    rw [this, mul_zero]

end Bec.Soft

#print axioms Bec.Soft.mat_mul
#print axioms Bec.Soft.hop_eq
