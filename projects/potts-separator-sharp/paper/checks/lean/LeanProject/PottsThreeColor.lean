import LeanProject.PottsThreeColorStatement
import LeanProject.PottsThreeColorReduction
import LeanProject.PottsThreeColorKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Machine-checked proof of `Challenge.frozen` for the 4,804-vertex three-color
counterexample (`n = 2400`, `q = 3`, `v = 1 / 872`, ratio in `(1.00320159, 1.00320160)`).

Uses outward-rounded fixed-point interval arithmetic packed via balanced
Kronecker substitution (`LeanProject.PottsThreeColorKernel`) so the triple
histogram convolutions execute as six exact integer multiplications inside
Lean 4's pure kernel.

No `sorry`, no `native_decide`, no custom axioms, and no new notation or
global instances.
-/

open scoped BigOperators

namespace PottsThreeColorProof

open PottsThreeColor PottsThreeColorReduction PottsThreeColorKernel

private def bRat : ℚ := 873 / 872

/-! ### 2. Soundness of outward-rounded integer arithmetic -/

private lemma div_floor_le_rat (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbQ]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma rat_le_divCeil (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ ((divCeil a b : ℕ) : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbQ]
  have hnat : a ≤ divCeil a b * b := by
    unfold divCeil
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hmul : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

private lemma one_shiftLeft_eq (k : ℕ) : (1 <<< k : ℕ) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma shiftRight_le_rat (a k : ℕ) :
    ((a >>> k : ℕ) : ℚ) ≤ (a : ℚ) / (2 : ℚ) ^ k := by
  rw [Nat.shiftRight_eq_div_pow]
  have h := div_floor_le_rat a (2 ^ k) (by positivity)
  simpa using h

private lemma rat_le_shiftRight_ceil (a k : ℕ) :
    (a : ℚ) / (2 : ℚ) ^ k ≤ (((a + ((1 <<< k) - 1)) >>> k : ℕ) : ℚ) := by
  rw [Nat.shiftRight_eq_div_pow, one_shiftLeft_eq]
  have h := rat_le_divCeil a (2 ^ k) (by positivity)
  simpa [divCeil, Nat.add_sub_assoc (Nat.one_le_two_pow)] using h

/-! ### 3. Recurrence soundness -/

private def pExact (i : ℕ) : ℚ := bRat ^ i

private def gExact (d i : ℕ) : ℚ := (250 : ℚ) ^ i * fRat bRat d i

private lemma gExact_zero_succ (i : ℕ) :
    gExact 0 (i + 1) = gExact 0 i * 250 * pExact i / ((i + 1 : ℕ) : ℚ) := by
  unfold gExact fRat pExact
  have hexp : (i + 1) * (i + 1 - 1) / 2 + 0 * (i + 1) =
      (i * (i - 1) / 2 + 0 * i) + i := by
    simp only [Nat.add_sub_cancel, zero_mul, add_zero]
    cases i with
    | zero => rfl
    | succ m =>
      have h1 : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
      simp only [Nat.add_sub_cancel]
      rw [h1, Nat.add_mul_div_right _ _ (by decide)]
  rw [hexp, pow_add, pow_succ, Nat.factorial_succ]
  push_cast
  have hf : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hf, hi]
  ring

private lemma gExact_succ_d (d i : ℕ) :
    gExact (d + 1) i = gExact d i * pExact i := by
  unfold gExact fRat pExact
  have hexp : i * (i - 1) / 2 + (d + 1) * i = (i * (i - 1) / 2 + d * i) + i := by ring
  rw [hexp, pow_add]
  ring

private def StateOk (st : State) : Prop :=
  (st.pLo : ℚ) / (2 : ℚ) ^ P ≤ pExact st.i ∧
  pExact st.i ≤ (st.pHi : ℚ) / (2 : ℚ) ^ P ∧
  (st.f0Lo : ℚ) / (2 : ℚ) ^ P ≤ gExact 0 st.i ∧
  gExact 0 st.i ≤ (st.f0Hi : ℚ) / (2 : ℚ) ^ P

private lemma initState_ok : StateOk initState := by
  unfold StateOk initState pExact gExact fRat
  rw [one_shiftLeft_eq]
  simp only [Nat.cast_pow, Nat.cast_ofNat, pow_zero, zero_mul, Nat.zero_div,
    add_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have h2 : (2 : ℚ) ^ P ≠ 0 := by positivity
  rw [div_self h2]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

private lemma stepState_ok {st : State} (h : StateOk st) : StateOk (stepState st) := by
  rcases h with ⟨hpLo, hpHi, hfLo, hfHi⟩
  have h2P : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h872 : (0 : ℚ) < 872 := by norm_num
  have hnext : (0 : ℚ) < ((st.i + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hp_nonneg : 0 ≤ pExact st.i := by unfold pExact bRat; positivity
  have hf_nonneg : 0 ≤ gExact 0 st.i := by
    unfold gExact fRat bRat
    have : (0 : ℚ) < (st.i.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  unfold StateOk stepState
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- pLo next
    have h1 := div_floor_le_rat (st.pLo * 873) 872 (by decide)
    have h2 : ((st.pLo * 873 / 872 : ℕ) : ℚ) / (2 : ℚ) ^ P ≤
        ((st.pLo : ℚ) / (2 : ℚ) ^ P) * (873 / 872 : ℚ) := by
      rw [div_le_iff₀ h2P]
      calc
        ((st.pLo * 873 / 872 : ℕ) : ℚ)
            ≤ ((st.pLo * 873 : ℕ) : ℚ) / 872 := h1
        _ = ((st.pLo : ℚ) / (2 : ℚ) ^ P) * (873 / 872 : ℚ) * (2 : ℚ) ^ P := by
            push_cast; field_simp [ne_of_gt h2P]
    calc
      ((st.pLo * 873 / 872 : ℕ) : ℚ) / (2 : ℚ) ^ P
          ≤ ((st.pLo : ℚ) / (2 : ℚ) ^ P) * (873 / 872 : ℚ) := h2
      _ ≤ pExact st.i * bRat := by
          unfold bRat; exact mul_le_mul_of_nonneg_right hpLo (by norm_num)
      _ = pExact (st.i + 1) := by unfold pExact; rw [pow_succ]
  · -- pHi next
    have h1 := rat_le_divCeil (st.pHi * 873) 872 (by decide)
    calc
      pExact (st.i + 1) = pExact st.i * bRat := by unfold pExact; rw [pow_succ]
      _ ≤ ((st.pHi : ℚ) / (2 : ℚ) ^ P) * (873 / 872 : ℚ) := by
          unfold bRat; exact mul_le_mul_of_nonneg_right hpHi (by norm_num)
      _ = (((st.pHi * 873 : ℕ) : ℚ) / 872) / (2 : ℚ) ^ P := by
          push_cast; ring
      _ ≤ ((divCeil (st.pHi * 873) 872 : ℕ) : ℚ) / (2 : ℚ) ^ P :=
          div_le_div_of_nonneg_right h1 (le_of_lt h2P)
  · -- f0Lo next
    have hden_pos : 0 < (1 <<< P) * (st.i + 1) := by
      rw [one_shiftLeft_eq]; positivity
    have h1 := div_floor_le_rat (st.f0Lo * 250 * st.pLo) ((1 <<< P) * (st.i + 1)) hden_pos
    rw [one_shiftLeft_eq] at h1
    have h2 : ((st.f0Lo * 250 * st.pLo / ((1 <<< P) * (st.i + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ P ≤
        ((st.f0Lo : ℚ) / (2 : ℚ) ^ P) * 250 * ((st.pLo : ℚ) / (2 : ℚ) ^ P) /
          ((st.i + 1 : ℕ) : ℚ) := by
      calc
        ((st.f0Lo * 250 * st.pLo / ((1 <<< P) * (st.i + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ P
            ≤ (((st.f0Lo * 250 * st.pLo : ℕ) : ℚ) / (((2 ^ P * (st.i + 1) : ℕ) : ℚ))) /
                (2 : ℚ) ^ P := div_le_div_of_nonneg_right h1 (le_of_lt h2P)
        _ = ((st.f0Lo : ℚ) / (2 : ℚ) ^ P) * 250 * ((st.pLo : ℚ) / (2 : ℚ) ^ P) /
              ((st.i + 1 : ℕ) : ℚ) := by
            push_cast; field_simp [ne_of_gt h2P, ne_of_gt hnext]
    have hmul : ((st.f0Lo : ℚ) / (2 : ℚ) ^ P) * 250 * ((st.pLo : ℚ) / (2 : ℚ) ^ P) ≤
        gExact 0 st.i * 250 * pExact st.i := by
      have hA : ((st.f0Lo : ℚ) / (2 : ℚ) ^ P) * 250 ≤ gExact 0 st.i * 250 :=
        mul_le_mul_of_nonneg_right hfLo (by norm_num)
      exact mul_le_mul hA hpLo (by positivity) (by positivity)
    calc
      ((st.f0Lo * 250 * st.pLo / ((1 <<< P) * (st.i + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ P
          ≤ ((st.f0Lo : ℚ) / (2 : ℚ) ^ P) * 250 * ((st.pLo : ℚ) / (2 : ℚ) ^ P) /
              ((st.i + 1 : ℕ) : ℚ) := h2
      _ ≤ gExact 0 st.i * 250 * pExact st.i / ((st.i + 1 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_right hmul (le_of_lt hnext)
      _ = gExact 0 (st.i + 1) := (gExact_zero_succ st.i).symm
  · -- f0Hi next
    have hden_pos : 0 < (1 <<< P) * (st.i + 1) := by
      rw [one_shiftLeft_eq]; positivity
    have h1 := rat_le_divCeil (st.f0Hi * 250 * st.pHi) ((1 <<< P) * (st.i + 1)) hden_pos
    rw [one_shiftLeft_eq] at h1
    have hmul : gExact 0 st.i * 250 * pExact st.i ≤
        ((st.f0Hi : ℚ) / (2 : ℚ) ^ P) * 250 * ((st.pHi : ℚ) / (2 : ℚ) ^ P) := by
      have hA : gExact 0 st.i * 250 ≤ ((st.f0Hi : ℚ) / (2 : ℚ) ^ P) * 250 :=
        mul_le_mul_of_nonneg_right hfHi (by norm_num)
      exact mul_le_mul hA hpHi hp_nonneg (by positivity)
    calc
      gExact 0 (st.i + 1) = gExact 0 st.i * 250 * pExact st.i / ((st.i + 1 : ℕ) : ℚ) :=
          gExact_zero_succ st.i
      _ ≤ ((st.f0Hi : ℚ) / (2 : ℚ) ^ P) * 250 * ((st.pHi : ℚ) / (2 : ℚ) ^ P) /
            ((st.i + 1 : ℕ) : ℚ) := div_le_div_of_nonneg_right hmul (le_of_lt hnext)
      _ = (((st.f0Hi * 250 * st.pHi : ℕ) : ℚ) / (((2 ^ P * (st.i + 1) : ℕ) : ℚ))) /
            (2 : ℚ) ^ P := by
          push_cast; field_simp [ne_of_gt h2P, ne_of_gt hnext]
      _ ≤ ((divCeil (st.f0Hi * 250 * st.pHi) ((1 <<< P) * (st.i + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ P :=
          div_le_div_of_nonneg_right h1 (le_of_lt h2P)

private def stateAt (i : ℕ) : State := stepState^[i] initState

private lemma stateAt_succ (i : ℕ) : stateAt (i + 1) = stepState (stateAt i) :=
  Function.iterate_succ_apply' stepState i initState

private lemma stateAt_i (i : ℕ) : (stateAt i).i = i := by
  induction i with
  | zero => rfl
  | succ k ih => rw [stateAt_succ]; simp [stepState, ih]

private lemma stateAt_ok (i : ℕ) : StateOk (stateAt i) := by
  induction i with
  | zero => exact initState_ok
  | succ k ih => rw [stateAt_succ]; exact stepState_ok ih

private def scaleRat : ℚ := (2 : ℚ) ^ K / (2 : ℚ) ^ P

private lemma scaleRat_pos : 0 < scaleRat := by unfold scaleRat; positivity

private lemma makeEntry_bounds {st : State} (h : StateOk st) :
    let e := makeEntry st
    scaleRat * (e.aLo : ℚ) ≤ gExact 0 st.i ∧ gExact 0 st.i ≤ scaleRat * (e.aHi : ℚ) ∧
    scaleRat * (e.bLo : ℚ) ≤ gExact 1 st.i ∧ gExact 1 st.i ≤ scaleRat * (e.bHi : ℚ) ∧
    scaleRat * (e.cLo : ℚ) ≤ gExact 2 st.i ∧ gExact 2 st.i ≤ scaleRat * (e.cHi : ℚ) ∧
    scaleRat * (e.eLo : ℚ) ≤ gExact 3 st.i ∧ gExact 3 st.i ≤ scaleRat * (e.eHi : ℚ) := by
  rcases h with ⟨hpLo, hpHi, hf0Lo, hf0Hi⟩
  have h2P : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h2K : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  have hp_nn : 0 ≤ pExact st.i := by unfold pExact bRat; positivity
  have hstep_d : ∀ (d : ℕ) (fl fh : ℕ),
      (fl : ℚ) / (2 : ℚ) ^ P ≤ gExact d st.i → gExact d st.i ≤ (fh : ℚ) / (2 : ℚ) ^ P →
      (((fl * st.pLo) >>> P : ℕ) : ℚ) / (2 : ℚ) ^ P ≤ gExact (d + 1) st.i ∧
      gExact (d + 1) st.i ≤ ((divCeil (fh * st.pHi) (1 <<< P) : ℕ) : ℚ) / (2 : ℚ) ^ P := by
    intro d fl fh hlo hhi
    have hg_nn : 0 ≤ gExact d st.i := by
      unfold gExact fRat bRat
      have : (0 : ℚ) < (st.i.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    constructor
    · have h1 := shiftRight_le_rat (fl * st.pLo) P
      calc
        (((fl * st.pLo) >>> P : ℕ) : ℚ) / (2 : ℚ) ^ P
            ≤ (((fl * st.pLo : ℕ) : ℚ) / (2 : ℚ) ^ P) / (2 : ℚ) ^ P :=
              div_le_div_of_nonneg_right h1 (le_of_lt h2P)
        _ = ((fl : ℚ) / (2 : ℚ) ^ P) * ((st.pLo : ℚ) / (2 : ℚ) ^ P) := by push_cast; ring
        _ ≤ gExact d st.i * pExact st.i := mul_le_mul hlo hpLo (by positivity) hg_nn
        _ = gExact (d + 1) st.i := (gExact_succ_d d st.i).symm
    · have h1 := rat_le_divCeil (fh * st.pHi) (1 <<< P) (by rw [one_shiftLeft_eq]; positivity)
      rw [one_shiftLeft_eq] at h1
      calc
        gExact (d + 1) st.i = gExact d st.i * pExact st.i := gExact_succ_d d st.i
        _ ≤ ((fh : ℚ) / (2 : ℚ) ^ P) * ((st.pHi : ℚ) / (2 : ℚ) ^ P) :=
            mul_le_mul hhi hpHi hp_nn (by positivity)
        _ = (((fh * st.pHi : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ)) / (2 : ℚ) ^ P := by push_cast; ring
        _ ≤ ((divCeil (fh * st.pHi) (1 <<< P) : ℕ) : ℚ) / (2 : ℚ) ^ P :=
            div_le_div_of_nonneg_right h1 (le_of_lt h2P)
  have hshift : ∀ (x : ℚ) (fl fh : ℕ),
      (fl : ℚ) / (2 : ℚ) ^ P ≤ x → x ≤ (fh : ℚ) / (2 : ℚ) ^ P →
      scaleRat * ((fl >>> K : ℕ) : ℚ) ≤ x ∧
      x ≤ scaleRat * (((fh + ((1 <<< K) - 1)) >>> K : ℕ) : ℚ) := by
    intro x fl fh hlo hhi
    unfold scaleRat
    constructor
    · have h1 := shiftRight_le_rat fl K
      calc
        (2 : ℚ) ^ K / (2 : ℚ) ^ P * ((fl >>> K : ℕ) : ℚ)
            ≤ (2 : ℚ) ^ K / (2 : ℚ) ^ P * ((fl : ℚ) / (2 : ℚ) ^ K) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (fl : ℚ) / (2 : ℚ) ^ P := by field_simp [ne_of_gt h2K, ne_of_gt h2P]
        _ ≤ x := hlo
    · have h1 := rat_le_shiftRight_ceil fh K
      calc
        x ≤ (fh : ℚ) / (2 : ℚ) ^ P := hhi
        _ = (2 : ℚ) ^ K / (2 : ℚ) ^ P * ((fh : ℚ) / (2 : ℚ) ^ K) := by
            field_simp [ne_of_gt h2K, ne_of_gt h2P]
        _ ≤ (2 : ℚ) ^ K / (2 : ℚ) ^ P * (((fh + ((1 <<< K) - 1)) >>> K : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  have ⟨hf1Lo, hf1Hi⟩ := hstep_d 0 st.f0Lo st.f0Hi hf0Lo hf0Hi
  have ⟨hf2Lo, hf2Hi⟩ := hstep_d 1 _ _ hf1Lo hf1Hi
  have ⟨hf3Lo, hf3Hi⟩ := hstep_d 2 _ _ hf2Lo hf2Hi
  have h0 := hshift (gExact 0 st.i) _ _ hf0Lo hf0Hi
  have h1 := hshift (gExact 1 st.i) _ _ hf1Lo hf1Hi
  have h2 := hshift (gExact 2 st.i) _ _ hf2Lo hf2Hi
  have h3 := hshift (gExact 3 st.i) _ _ hf3Lo hf3Hi
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-! ### 4. `buildPack` polynomial representation -/

private def coeffA (isHi : Bool) (i : ℕ) : ℕ :=
  if isHi then (makeEntry (stateAt i)).aHi else (makeEntry (stateAt i)).aLo
private def coeffB (isHi : Bool) (i : ℕ) : ℕ :=
  if isHi then (makeEntry (stateAt i)).bHi else (makeEntry (stateAt i)).bLo
private def coeffC (isHi : Bool) (i : ℕ) : ℕ :=
  if isHi then (makeEntry (stateAt i)).cHi else (makeEntry (stateAt i)).cLo
private def coeffE (isHi : Bool) (i : ℕ) : ℕ :=
  if isHi then (makeEntry (stateAt i)).eHi else (makeEntry (stateAt i)).eLo

private def M : ℕ := 2 ^ SHIFT

private def polySum (u : ℕ → ℕ) (start count : ℕ) : ℕ :=
  ∑ k ∈ Finset.range count, u (start + k) * M ^ k

private lemma shiftLeft_mul_SHIFT (x k : ℕ) : x <<< (k * SHIFT) = x * M ^ k := by
  rw [Nat.shiftLeft_eq, mul_comm k SHIFT, pow_mul]
  rfl

private lemma polySum_split (u : ℕ → ℕ) (start h1 h2 : ℕ) :
    polySum u start (h1 + h2) = polySum u start h1 + (polySum u (start + h1) h2 <<< (h1 * SHIFT)) := by
  unfold polySum
  rw [shiftLeft_mul_SHIFT, Finset.sum_range_add, Finset.sum_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Nat.add_assoc, Nat.pow_add M h1 k, ← Nat.mul_assoc, Nat.mul_right_comm]

private lemma buildPack_spec (f start count : ℕ) (hcount : count ≤ 2 ^ f) :
    let pk := buildPack (stateAt start) count (f + 1)
    pk.st = stateAt (start + count) ∧
    pk.len = count ∧
    pk.aLo = polySum (coeffA false) start count ∧
    pk.aHi = polySum (coeffA true) start count ∧
    pk.bLo = polySum (coeffB false) start count ∧
    pk.bHi = polySum (coeffB true) start count ∧
    pk.cLo = polySum (coeffC false) start count ∧
    pk.cHi = polySum (coeffC true) start count ∧
    pk.eLo = polySum (coeffE false) start count ∧
    pk.eHi = polySum (coeffE true) start count ∧
    (pk.ok = true → ∀ k < count,
      coeffA true (start + k) < boundCoeff ∧
      coeffB true (start + k) < boundCoeff ∧
      coeffC true (start + k) < boundCoeff ∧
      coeffE true (start + k) < boundCoeff) := by
  induction f generalizing start count with
  | zero =>
    have hle : count ≤ 1 := by simpa using hcount
    have hcases : count = 0 ∨ count = 1 := by omega
    rcases hcases with rfl | rfl
    · simp [buildPack, polySum]
    · have h10 : ((1 : ℕ) == 0) = false := rfl
      have h11 : ((1 : ℕ) == 1) = true := rfl
      dsimp only
      rw [buildPack, h10, h11]
      simp only [Bool.false_eq_true, ↓reduceIte, polySum, stateAt_succ, coeffA, coeffB, coeffC,
        coeffE, Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one, Bool.and_eq_true,
        decide_eq_true_eq, true_and]
      rintro ⟨⟨⟨ha, hb⟩, hc⟩, he⟩ k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using ⟨ha, hb, hc, he⟩
  | succ f ih =>
    by_cases h0 : count = 0
    · subst h0
      simp [buildPack, polySum]
    · by_cases h1 : count = 1
      · subst h1
        have h10 : ((1 : ℕ) == 0) = false := rfl
        have h11 : ((1 : ℕ) == 1) = true := rfl
        dsimp only
        rw [buildPack, h10, h11]
        simp only [Bool.false_eq_true, ↓reduceIte, polySum, stateAt_succ, coeffA, coeffB, coeffC,
          coeffE, Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one, Bool.and_eq_true,
          decide_eq_true_eq, true_and]
        rintro ⟨⟨⟨ha, hb⟩, hc⟩, he⟩ k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using ⟨ha, hb, hc, he⟩
      · have hge2 : 2 ≤ count := by omega
        have hhalf : count / 2 ≤ 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
          omega
        have hrem : count - count / 2 ≤ 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
          omega
        have hL := ih start (count / 2) hhalf
        have hR := ih (start + count / 2) (count - count / 2) hrem
        rcases hL with ⟨hLst, hLlen, hLaLo, hLaHi, hLbLo, hLbHi, hLcLo, hLcHi, hLeLo, hLeHi, hLok⟩
        rcases hR with ⟨hRst, hRlen, hRaLo, hRaHi, hRbLo, hRbHi, hRcLo, hRcHi, hReLo, hReHi, hRok⟩
        have hsplit : count / 2 + (count - count / 2) = count := by omega
        have hbeq0 : (count == 0) = false := beq_false_of_ne h0
        have hbeq1 : (count == 1) = false := beq_false_of_ne h1
        dsimp only
        rw [buildPack, hbeq0, hbeq1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hLst, hLlen]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hRst, Nat.add_assoc, hsplit]
        · rw [hRlen, hsplit]
        · rw [hLaLo, hRaLo, ← polySum_split, hsplit]
        · rw [hLaHi, hRaHi, ← polySum_split, hsplit]
        · rw [hLbLo, hRbLo, ← polySum_split, hsplit]
        · rw [hLbHi, hRbHi, ← polySum_split, hsplit]
        · rw [hLcLo, hRcLo, ← polySum_split, hsplit]
        · rw [hLcHi, hRcHi, ← polySum_split, hsplit]
        · rw [hLeLo, hReLo, ← polySum_split, hsplit]
        · rw [hLeHi, hReHi, ← polySum_split, hsplit]
        · intro hok k hk
          rw [Bool.and_eq_true] at hok
          by_cases hkL : k < count / 2
          · exact hLok hok.1 k hkL
          · have hkR : k - count / 2 < count - count / 2 := by omega
            have hidx : start + count / 2 + (k - count / 2) = start + k := by omega
            have res := hRok hok.2 (k - count / 2) hkR
            rwa [hidx] at res

/-! ### 5. Kronecker triple-product coefficient extraction -/

private lemma geom_sum_lt (n m : ℕ) (hm : 1 ≤ m) (c : ℕ → ℕ) (hc : ∀ s < n, c s < m) :
    (∑ s ∈ Finset.range n, c s * m ^ s) < m ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlt : (∑ s ∈ Finset.range k, c s * m ^ s) < m ^ k :=
      ih fun s hs => hc s (Nat.lt_succ_of_lt hs)
    have hck : c k ≤ m - 1 := Nat.le_sub_one_of_lt (hc k (Nat.lt_succ_self k))
    have hstep : c k * m ^ k ≤ (m - 1) * m ^ k := Nat.mul_le_mul_right _ hck
    have hpow : m ^ k + (m - 1) * m ^ k = m ^ (k + 1) := by
      have : (1 + (m - 1)) * m ^ k = m * m ^ k := by
        congr 1; omega
      rw [pow_succ, mul_comm (m ^ k) m, ← this]
      ring
    omega

private lemma kronecker_triple_coeff (n B : ℕ) (u v w : ℕ → ℕ)
    (hu : ∀ i ≤ n, u i < B) (hv : ∀ j ≤ n, v j < B) (hw : ∀ k ≤ n, w k < B)
    (hM : (n + 1) ^ 2 * B ^ 3 < M) :
    ((polySum u 0 (n + 1) * polySum v 0 (n + 1) * polySum w 0 (n + 1)) / M ^ n) % M =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1 - i), u i * v j * w (n - i - j) := by
  have hMpos : 0 < M := by unfold M; positivity
  let R := Finset.range (n + 1)
  let T := R ×ˢ (R ×ˢ R)
  have hexpand :
      polySum u 0 (n + 1) * polySum v 0 (n + 1) * polySum w 0 (n + 1) =
        ∑ p ∈ T, u p.1 * v p.2.1 * w p.2.2 * M ^ (p.1 + p.2.1 + p.2.2) := by
    unfold polySum
    simp only [zero_add]
    rw [mul_assoc]
    have h1 : (∑ k ∈ R, v k * M ^ k) * (∑ k ∈ R, w k * M ^ k) =
        ∑ p ∈ R ×ˢ R, (v p.1 * M ^ p.1) * (w p.2 * M ^ p.2) := by
      rw [Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [h1]
    have h2 : (∑ k ∈ R, u k * M ^ k) * (∑ p ∈ R ×ˢ R, (v p.1 * M ^ p.1) * (w p.2 * M ^ p.2)) =
        ∑ p ∈ T, (u p.1 * M ^ p.1) * ((v p.2.1 * M ^ p.2.1) * (w p.2.2 * M ^ p.2.2)) := by
      dsimp only [T]
      rw [Finset.sum_mul, Finset.sum_product (s := R) (t := R ×ˢ R)]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [h2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.pow_add M (p.1 + p.2.1) p.2.2, Nat.pow_add M p.1 p.2.1]
    ac_rfl
  let coeff (s : ℕ) : ℕ :=
    ∑ p ∈ T.filter (fun p => p.1 + p.2.1 + p.2.2 = s), u p.1 * v p.2.1 * w p.2.2
  have hgroup :
      (∑ p ∈ T, u p.1 * v p.2.1 * w p.2.2 * M ^ (p.1 + p.2.1 + p.2.2)) =
        ∑ s ∈ Finset.range (3 * n + 1), coeff s * M ^ s := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (t := Finset.range (3 * n + 1))]
    · refine Finset.sum_congr rfl fun s _ => ?_
      unfold coeff
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    · intro p hp
      simp only [T, R, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_range]
      omega
  have hcoeff_lt : ∀ s, coeff s < M := by
    intro s
    have hcard : (T.filter (fun p => p.1 + p.2.1 + p.2.2 = s)).card ≤ (n + 1) ^ 2 := by
      have hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
          ↑(T.filter (fun p => p.1 + p.2.1 + p.2.2 = s)) := by
        intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨i1, j1, k1⟩
        rcases p2 with ⟨i2, j2, k2⟩
        dsimp only at hp1 hp2 heq
        have hk : k1 = k2 := by omega
        rw [heq.1, heq.2, hk]
      have himg : (T.filter (fun p => p.1 + p.2.1 + p.2.2 = s)).image
          (fun p => (p.1, p.2.1)) ⊆ R ×ˢ R := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [Finset.mem_filter, T, Finset.mem_product] at hp
        exact Finset.mem_product.mpr ⟨hp.1.1, hp.1.2.1⟩
      calc
        (T.filter (fun p => p.1 + p.2.1 + p.2.2 = s)).card
            = ((T.filter (fun p => p.1 + p.2.1 + p.2.2 = s)).image (fun p => (p.1, p.2.1))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (R ×ˢ R).card := Finset.card_le_card himg
        _ = (n + 1) ^ 2 := by simp [R, sq]
    have hterm : ∀ p ∈ T.filter (fun p => p.1 + p.2.1 + p.2.2 = s),
        u p.1 * v p.2.1 * w p.2.2 ≤ B ^ 3 := by
      intro p hp
      simp only [Finset.mem_filter, T, R, Finset.mem_product, Finset.mem_range] at hp
      have h1 : u p.1 ≤ B := le_of_lt (hu p.1 (by omega))
      have h2 : v p.2.1 ≤ B := le_of_lt (hv p.2.1 (by omega))
      have h3 : w p.2.2 ≤ B := le_of_lt (hw p.2.2 (by omega))
      calc
        u p.1 * v p.2.1 * w p.2.2 ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = B ^ 3 := by ring
    calc
      coeff s ≤ ∑ _ ∈ T.filter (fun p => p.1 + p.2.1 + p.2.2 = s), B ^ 3 :=
        Finset.sum_le_sum hterm
      _ = (T.filter (fun p => p.1 + p.2.1 + p.2.2 = s)).card * B ^ 3 := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n + 1) ^ 2 * B ^ 3 := Nat.mul_le_mul_right _ hcard
      _ < M := hM
  -- Split `∑ s ∈ range (3*n + 1)` into `< n`, `= n`, and `> n`.
  have hsplit_sum :
      (∑ s ∈ Finset.range (3 * n + 1), coeff s * M ^ s) =
        (∑ s ∈ Finset.range n, coeff s * M ^ s) +
        (coeff n + (∑ t ∈ Finset.range (2 * n), coeff (n + 1 + t) * M ^ t) * M) * M ^ n := by
    have h3n : 3 * n + 1 = (n + 1) + 2 * n := by omega
    rw [h3n, Finset.sum_range_add, Finset.sum_range_succ]
    have hhigh :
        (∑ t ∈ Finset.range (2 * n), coeff (n + 1 + t) * M ^ (n + 1 + t)) =
          (∑ t ∈ Finset.range (2 * n), coeff (n + 1 + t) * M ^ t) * M * M ^ n := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, pow_succ]
      ring
    rw [hhigh]
    ring
  have hlow_lt : (∑ s ∈ Finset.range n, coeff s * M ^ s) < M ^ n :=
    geom_sum_lt n M (by omega) coeff fun s _ => hcoeff_lt s
  rw [hexpand, hgroup, hsplit_sum]
  rw [Nat.add_mul_div_right _ _ (pow_pos hMpos n)]
  rw [Nat.div_eq_of_lt hlow_lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcoeff_lt n)]
  -- Match `coeff n` with the triangular sum.
  let S : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (n + 1)).sigma fun i => Finset.range (n + 1 - i)
  have htri :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), u i * v j * w (n - i - j)) =
        ∑ q ∈ S, u q.1 * v q.2 * w (n - q.1 - q.2) := by
    rw [Finset.sum_sigma']
  rw [htri]
  unfold coeff
  refine Finset.sum_bij (fun p _ => ⟨p.1, p.2.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, T, R, Finset.mem_product, Finset.mem_range] at hp
    simp only [S, Finset.mem_sigma, Finset.mem_range]
    omega
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases p1 with ⟨i1, j1, k1⟩
    rcases p2 with ⟨i2, j2, k2⟩
    dsimp only at hp1 hp2 heq
    have hk : k1 = k2 := by omega
    rw [heq.1, heq.2, hk]
  · intro ⟨i, j⟩ hq
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨(i, j, n - i - j), ?_, rfl⟩
    simp only [Finset.mem_filter, T, R, Finset.mem_product, Finset.mem_range]
    omega
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hk : n - p.1 - p.2.1 = p.2.2 := by omega
    rw [hk]

/-! ### 6. Connecting Kronecker integer bounds to exact rational sums `A, B, C` -/

private lemma histSum_scaled (n d0 d1 d2 : ℕ) :
    (250 : ℚ) ^ n * histSum bRat n d0 d1 d2 =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1 - i),
          gExact d0 i * gExact d1 j * gExact d2 (n - i - j) := by
  unfold histSum gExact
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hsum : i + j + (n - i - j) = n := by omega
  calc
    (250 : ℚ) ^ n * (fRat bRat d0 i * fRat bRat d1 j * fRat bRat d2 (n - i - j))
        = (250 : ℚ) ^ (i + j + (n - i - j)) *
            (fRat bRat d0 i * fRat bRat d1 j * fRat bRat d2 (n - i - j)) := by rw [hsum]
    _ = (250 : ℚ) ^ i * fRat bRat d0 i * ((250 : ℚ) ^ j * fRat bRat d1 j) *
          ((250 : ℚ) ^ (n - i - j) * fRat bRat d2 (n - i - j)) := by
        rw [pow_add, pow_add]; ring

private lemma coeff_bounds_at (i : ℕ) :
    scaleRat * (coeffA false i : ℚ) ≤ gExact 0 i ∧ gExact 0 i ≤ scaleRat * (coeffA true i : ℚ) ∧
    scaleRat * (coeffB false i : ℚ) ≤ gExact 1 i ∧ gExact 1 i ≤ scaleRat * (coeffB true i : ℚ) ∧
    scaleRat * (coeffC false i : ℚ) ≤ gExact 2 i ∧ gExact 2 i ≤ scaleRat * (coeffC true i : ℚ) ∧
    scaleRat * (coeffE false i : ℚ) ≤ gExact 3 i ∧ gExact 3 i ≤ scaleRat * (coeffE true i : ℚ) := by
  have h := makeEntry_bounds (stateAt_ok i)
  rw [stateAt_i i] at h
  dsimp only at h
  simp only [coeffA, coeffB, coeffC, coeffE, Bool.false_eq_true, ↓reduceIte]
  exact h

private lemma triple_sum_enclose (n d0 d1 d2 : ℕ) (s : ℚ) (hs : 0 < s)
    (uL uH vL vH wL wH : ℕ → ℕ)
    (hu : ∀ i, s * (uL i : ℚ) ≤ gExact d0 i ∧ gExact d0 i ≤ s * (uH i : ℚ))
    (hv : ∀ j, s * (vL j : ℚ) ≤ gExact d1 j ∧ gExact d1 j ≤ s * (vH j : ℚ))
    (hw : ∀ k, s * (wL k : ℚ) ≤ gExact d2 k ∧ gExact d2 k ≤ s * (wH k : ℚ)) :
    let sumL := ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      uL i * vL j * wL (n - i - j)
    let sumH := ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      uH i * vH j * wH (n - i - j)
    s ^ 3 * (sumL : ℚ) ≤ (250 : ℚ) ^ n * histSum bRat n d0 d1 d2 ∧
    (250 : ℚ) ^ n * histSum bRat n d0 d1 d2 ≤ s ^ 3 * (sumH : ℚ) := by
  have hs_nn : 0 ≤ s := le_of_lt hs
  have hg_nn : ∀ d m, 0 ≤ gExact d m := by
    intro d m; unfold gExact fRat bRat
    have : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  rw [histSum_scaled n]
  constructor
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (hu i).1
    have h2 := (hv j).1
    have h3 := (hw (n - i - j)).1
    have hmul : (s * (uL i : ℚ)) * (s * (vL j : ℚ)) * (s * (wL (n - i - j) : ℚ)) ≤
        gExact d0 i * gExact d1 j * gExact d2 (n - i - j) :=
      mul_le_mul
        (mul_le_mul h1 h2 (mul_nonneg hs_nn (Nat.cast_nonneg _)) (hg_nn d0 i))
        h3 (mul_nonneg hs_nn (Nat.cast_nonneg _)) (mul_nonneg (hg_nn d0 i) (hg_nn d1 j))
    calc
      s ^ 3 * ((uL i : ℚ) * (vL j : ℚ) * (wL (n - i - j) : ℚ))
          = (s * (uL i : ℚ)) * (s * (vL j : ℚ)) * (s * (wL (n - i - j) : ℚ)) := by ring
      _ ≤ gExact d0 i * gExact d1 j * gExact d2 (n - i - j) := hmul
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (hu i).2
    have h2 := (hv j).2
    have h3 := (hw (n - i - j)).2
    have hmul : gExact d0 i * gExact d1 j * gExact d2 (n - i - j) ≤
        (s * (uH i : ℚ)) * (s * (vH j : ℚ)) * (s * (wH (n - i - j) : ℚ)) :=
      mul_le_mul
        (mul_le_mul h1 h2 (hg_nn d1 j) (mul_nonneg hs_nn (Nat.cast_nonneg _)))
        h3 (hg_nn d2 (n - i - j))
        (mul_nonneg (mul_nonneg hs_nn (Nat.cast_nonneg _)) (mul_nonneg hs_nn (Nat.cast_nonneg _)))
    calc
      gExact d0 i * gExact d1 j * gExact d2 (n - i - j)
          ≤ (s * (uH i : ℚ)) * (s * (vH j : ℚ)) * (s * (wH (n - i - j) : ℚ)) := hmul
      _ = s ^ 3 * ((uH i : ℚ) * (vH j : ℚ) * (wH (n - i - j) : ℚ)) := by ring

private lemma coeffN_eq_kronecker (p1 p2 p3 : ℕ) :
    coeffN p1 p2 p3 = ((p1 * p2 * p3) / M ^ N) % M := by
  unfold coeffN M
  rw [Nat.shiftRight_eq_div_pow, one_shiftLeft_eq, mul_comm N SHIFT, pow_mul]

private lemma verifyPack_elim (pk : Pack) (h : verifyPack pk = true) :
    pk.ok = true ∧
    verifyNums
      (coeffN pk.eLo pk.aLo pk.aLo) (coeffN pk.eHi pk.aHi pk.aHi)
      (coeffN pk.cLo pk.bLo pk.aLo) (coeffN pk.cHi pk.bHi pk.aHi)
      (coeffN pk.bLo pk.bLo pk.bLo) (coeffN pk.bHi pk.bHi pk.bHi) = true := by
  unfold verifyPack at h
  cases hok : pk.ok
  · simp [hok] at h
  · simp [hok] at h
    exact ⟨rfl, h⟩

private lemma verifyNums_sound (aLo aHi bLo bHi cLo cHi : ℕ)
    (hver : verifyNums aLo aHi bLo bHi cLo cHi = true)
    (A B C : ℚ)
    (hA_pos : 0 < A) (hB_pos : 0 < B) (hC_pos : 0 < C)
    (hA_enc : (aLo : ℚ) ≤ A ∧ A ≤ (aHi : ℚ))
    (hB_enc : (bLo : ℚ) ≤ B ∧ B ≤ (bHi : ℚ))
    (hC_enc : (cLo : ℚ) ≤ C ∧ C ≤ (cHi : ℚ)) :
    let S := A + 2 * B
    let D := 2 * B + C
    let X := A - B
    let Y := B - C
    0 < X * S + Y * D ∧
    (100320159 : ℚ) / 100000000 <
      ((X ^ 2 + 2 * Y ^ 2) * (S ^ 2 + 2 * D ^ 2)) / (2 * (X * S + Y * D) ^ 2) ∧
    ((X ^ 2 + 2 * Y ^ 2) * (S ^ 2 + 2 * D ^ 2)) / (2 * (X * S + Y * D) ^ 2) <
      (100320160 : ℚ) / 100000000 := by
  unfold verifyNums at hver
  have hcond : aLo > bHi ∧ bLo > cHi := by
    by_cases h1 : aLo > bHi
    · by_cases h2 : bLo > cHi
      · exact ⟨h1, h2⟩
      · simp [h1, h2] at hver
    · simp [h1] at hver
  rcases hcond with ⟨haLo_gt_bHi, hbLo_gt_cHi⟩
  simp only [haLo_gt_bHi, hbLo_gt_cHi, decide_true, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨hnum_lo_gt, hnum_hi_lt⟩
  intro S D X Y
  have haLo_le_aHi : aLo ≤ aHi := by
    have : (aLo : ℚ) ≤ (aHi : ℚ) := hA_enc.1.trans hA_enc.2
    exact_mod_cast this
  have hbLo_le_bHi : bLo ≤ bHi := by
    have : (bLo : ℚ) ≤ (bHi : ℚ) := hB_enc.1.trans hB_enc.2
    exact_mod_cast this
  have hcLo_le_cHi : cLo ≤ cHi := by
    have : (cLo : ℚ) ≤ (cHi : ℚ) := hC_enc.1.trans hC_enc.2
    exact_mod_cast this
  have hxLo_pos : (0 : ℚ) < ((aLo - bHi : ℕ) : ℚ) := by
    have : 0 < aLo - bHi := by omega
    exact_mod_cast this
  have hyLo_pos : (0 : ℚ) < ((bLo - cHi : ℕ) : ℚ) := by
    have : 0 < bLo - cHi := by omega
    exact_mod_cast this
  have hX_enc : ((aLo - bHi : ℕ) : ℚ) ≤ X ∧ X ≤ ((aHi - bLo : ℕ) : ℚ) := by
    have h1 : bHi ≤ aLo := le_of_lt haLo_gt_bHi
    have h2 : bLo ≤ aHi := le_trans hbLo_le_bHi (le_trans h1 haLo_le_aHi)
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    dsimp only [X]
    constructor <;> linarith [hA_enc.1, hA_enc.2, hB_enc.1, hB_enc.2]
  have hY_enc : ((bLo - cHi : ℕ) : ℚ) ≤ Y ∧ Y ≤ ((bHi - cLo : ℕ) : ℚ) := by
    have h1 : cHi ≤ bLo := le_of_lt hbLo_gt_cHi
    have h2 : cLo ≤ bHi := le_trans hcLo_le_cHi (le_trans h1 hbLo_le_bHi)
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    dsimp only [Y]
    constructor <;> linarith [hB_enc.1, hB_enc.2, hC_enc.1, hC_enc.2]
  have hS_enc : ((aLo + 2 * bLo : ℕ) : ℚ) ≤ S ∧ S ≤ ((aHi + 2 * bHi : ℕ) : ℚ) := by
    push_cast; dsimp only [S]
    constructor <;> linarith [hA_enc.1, hA_enc.2, hB_enc.1, hB_enc.2]
  have hD_enc : ((2 * bLo + cLo : ℕ) : ℚ) ≤ D ∧ D ≤ ((2 * bHi + cHi : ℕ) : ℚ) := by
    push_cast; dsimp only [D]
    constructor <;> linarith [hB_enc.1, hB_enc.2, hC_enc.1, hC_enc.2]
  have hX_pos : 0 < X := lt_of_lt_of_le hxLo_pos hX_enc.1
  have hY_pos : 0 < Y := lt_of_lt_of_le hyLo_pos hY_enc.1
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hXSYD_pos : 0 < X * S + Y * D := by positivity
  have hloQ : (100320159 : ℚ) *
      (2 * (((aHi - bLo : ℕ) : ℚ) * ((aHi + 2 * bHi : ℕ) : ℚ) +
            ((bHi - cLo : ℕ) : ℚ) * ((2 * bHi + cHi : ℕ) : ℚ)) ^ 2) <
      (100000000 : ℚ) *
      ((((aLo - bHi : ℕ) : ℚ) ^ 2 + 2 * ((bLo - cHi : ℕ) : ℚ) ^ 2) *
       (((aLo + 2 * bLo : ℕ) : ℚ) ^ 2 + 2 * ((2 * bLo + cLo : ℕ) : ℚ) ^ 2)) := by
    have hq : ((100320159 *
        (2 * ((aHi - bLo) * (aHi + 2 * bHi) + (bHi - cLo) * (2 * bHi + cHi)) *
             ((aHi - bLo) * (aHi + 2 * bHi) + (bHi - cLo) * (2 * bHi + cHi))) : ℕ) : ℚ) <
        ((100000000 *
        (((aLo - bHi) * (aLo - bHi) + 2 * (bLo - cHi) * (bLo - cHi)) *
         ((aLo + 2 * bLo) * (aLo + 2 * bLo) + 2 * (2 * bLo + cLo) * (2 * bLo + cLo))) : ℕ) : ℚ) := by
      exact_mod_cast hnum_lo_gt
    push_cast at hq ⊢
    convert hq using 1 <;> ring
  have hhiQ : (100000000 : ℚ) *
      ((((aHi - bLo : ℕ) : ℚ) ^ 2 + 2 * ((bHi - cLo : ℕ) : ℚ) ^ 2) *
       (((aHi + 2 * bHi : ℕ) : ℚ) ^ 2 + 2 * ((2 * bHi + cHi : ℕ) : ℚ) ^ 2)) <
      (100320160 : ℚ) *
      (2 * (((aLo - bHi : ℕ) : ℚ) * ((aLo + 2 * bLo : ℕ) : ℚ) +
            ((bLo - cHi : ℕ) : ℚ) * ((2 * bLo + cLo : ℕ) : ℚ)) ^ 2) := by
    have hq : ((100000000 *
        (((aHi - bLo) * (aHi - bLo) + 2 * (bHi - cLo) * (bHi - cLo)) *
         ((aHi + 2 * bHi) * (aHi + 2 * bHi) + 2 * (2 * bHi + cHi) * (2 * bHi + cHi))) : ℕ) : ℚ) <
        ((100320160 *
        (2 * ((aLo - bHi) * (aLo + 2 * bLo) + (bLo - cHi) * (2 * bLo + cLo)) *
             ((aLo - bHi) * (aLo + 2 * bLo) + (bLo - cHi) * (2 * bLo + cLo))) : ℕ) : ℚ) := by
      exact_mod_cast hnum_hi_lt
    push_cast at hq ⊢
    convert hq using 1 <;> ring
  have hsq_le : ∀ (u v : ℚ), 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := by
    intro u v hu huv
    rw [sq, sq]
    exact mul_le_mul huv huv hu (le_trans hu huv)
  have hnum_ge : (((aLo - bHi : ℕ) : ℚ) ^ 2 + 2 * ((bLo - cHi : ℕ) : ℚ) ^ 2) *
      (((aLo + 2 * bLo : ℕ) : ℚ) ^ 2 + 2 * ((2 * bLo + cLo : ℕ) : ℚ) ^ 2) ≤
      (X ^ 2 + 2 * Y ^ 2) * (S ^ 2 + 2 * D ^ 2) := by
    have h1 : ((aLo - bHi : ℕ) : ℚ) ^ 2 ≤ X ^ 2 := hsq_le _ _ (by positivity) hX_enc.1
    have h2 : ((bLo - cHi : ℕ) : ℚ) ^ 2 ≤ Y ^ 2 := hsq_le _ _ (by positivity) hY_enc.1
    have h3 : ((aLo + 2 * bLo : ℕ) : ℚ) ^ 2 ≤ S ^ 2 := hsq_le _ _ (by positivity) hS_enc.1
    have h4 : ((2 * bLo + cLo : ℕ) : ℚ) ^ 2 ≤ D ^ 2 := hsq_le _ _ (by positivity) hD_enc.1
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hnum_le : (X ^ 2 + 2 * Y ^ 2) * (S ^ 2 + 2 * D ^ 2) ≤
      (((aHi - bLo : ℕ) : ℚ) ^ 2 + 2 * ((bHi - cLo : ℕ) : ℚ) ^ 2) *
      (((aHi + 2 * bHi : ℕ) : ℚ) ^ 2 + 2 * ((2 * bHi + cHi : ℕ) : ℚ) ^ 2) := by
    have h1 : X ^ 2 ≤ ((aHi - bLo : ℕ) : ℚ) ^ 2 := hsq_le _ _ (le_of_lt hX_pos) hX_enc.2
    have h2 : Y ^ 2 ≤ ((bHi - cLo : ℕ) : ℚ) ^ 2 := hsq_le _ _ (le_of_lt hY_pos) hY_enc.2
    have h3 : S ^ 2 ≤ ((aHi + 2 * bHi : ℕ) : ℚ) ^ 2 := hsq_le _ _ (le_of_lt hS_pos) hS_enc.2
    have h4 : D ^ 2 ≤ ((2 * bHi + cHi : ℕ) : ℚ) ^ 2 := hsq_le _ _ (le_of_lt hD_pos) hD_enc.2
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hden_ge : 2 * (((aLo - bHi : ℕ) : ℚ) * ((aLo + 2 * bLo : ℕ) : ℚ) +
      ((bLo - cHi : ℕ) : ℚ) * ((2 * bLo + cLo : ℕ) : ℚ)) ^ 2 ≤ 2 * (X * S + Y * D) ^ 2 := by
    have h1 : ((aLo - bHi : ℕ) : ℚ) * ((aLo + 2 * bLo : ℕ) : ℚ) ≤ X * S :=
      mul_le_mul hX_enc.1 hS_enc.1 (by positivity) (le_of_lt hX_pos)
    have h2 : ((bLo - cHi : ℕ) : ℚ) * ((2 * bLo + cLo : ℕ) : ℚ) ≤ Y * D :=
      mul_le_mul hY_enc.1 hD_enc.1 (by positivity) (le_of_lt hY_pos)
    have h3 := hsq_le _ _ (by positivity) (add_le_add h1 h2)
    linarith
  have hden_le : 2 * (X * S + Y * D) ^ 2 ≤ 2 * (((aHi - bLo : ℕ) : ℚ) * ((aHi + 2 * bHi : ℕ) : ℚ) +
      ((bHi - cLo : ℕ) : ℚ) * ((2 * bHi + cHi : ℕ) : ℚ)) ^ 2 := by
    have h1 : X * S ≤ ((aHi - bLo : ℕ) : ℚ) * ((aHi + 2 * bHi : ℕ) : ℚ) :=
      mul_le_mul hX_enc.2 hS_enc.2 (le_of_lt hS_pos) (by positivity)
    have h2 : Y * D ≤ ((bHi - cLo : ℕ) : ℚ) * ((2 * bHi + cHi : ℕ) : ℚ) :=
      mul_le_mul hY_enc.2 hD_enc.2 (le_of_lt hD_pos) (by positivity)
    have h3 := hsq_le _ _ (le_of_lt hXSYD_pos) (add_le_add h1 h2)
    linarith
  refine ⟨hXSYD_pos, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [hloQ, hnum_ge, hden_le]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [hhiQ, hnum_le, hden_ge]

private lemma scale_xy_inv (c A0 B0 C0' : ℚ) (hc : c ≠ 0)
    (hden : (A0 + 2 * B0) ^ 2 + 2 * (2 * B0 + C0') ^ 2 ≠ 0) :
    ((A0 - B0) ^ 2 + 2 * (B0 - C0') ^ 2) / ((A0 + 2 * B0) ^ 2 + 2 * (2 * B0 + C0') ^ 2) =
    ((c * A0 - c * B0) ^ 2 + 2 * (c * B0 - c * C0') ^ 2) /
      ((c * A0 + 2 * (c * B0)) ^ 2 + 2 * (2 * (c * B0) + c * C0') ^ 2) := by
  have hden2 : (c * A0 + 2 * (c * B0)) ^ 2 + 2 * (2 * (c * B0) + c * C0') ^ 2 ≠ 0 := by
    have hfac : (c * A0 + 2 * (c * B0)) ^ 2 + 2 * (2 * (c * B0) + c * C0') ^ 2 =
        c ^ 2 * ((A0 + 2 * B0) ^ 2 + 2 * (2 * B0 + C0') ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hc) hden
  field_simp [hden, hden2]

private lemma scale_cross_inv (c A0 B0 C0' : ℚ) (hc : c ≠ 0)
    (hden : (A0 + 2 * B0) ^ 2 + 2 * (2 * B0 + C0') ^ 2 ≠ 0) :
    ((A0 - B0) * (A0 + 2 * B0) + (B0 - C0') * (2 * B0 + C0')) /
      ((A0 + 2 * B0) ^ 2 + 2 * (2 * B0 + C0') ^ 2) =
    ((c * A0 - c * B0) * (c * A0 + 2 * (c * B0)) +
      (c * B0 - c * C0') * (2 * (c * B0) + c * C0')) /
      ((c * A0 + 2 * (c * B0)) ^ 2 + 2 * (2 * (c * B0) + c * C0') ^ 2) := by
  have hden2 : (c * A0 + 2 * (c * B0)) ^ 2 + 2 * (2 * (c * B0) + c * C0') ^ 2 ≠ 0 := by
    have hfac : (c * A0 + 2 * (c * B0)) ^ 2 + 2 * (2 * (c * B0) + c * C0') ^ 2 =
        c ^ 2 * ((A0 + 2 * B0) ^ 2 + 2 * (2 * B0 + C0') ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hc) hden
  field_simp [hden, hden2]

end PottsThreeColorProof

namespace Solution

open PottsThreeColor PottsThreeColorReduction PottsThreeColorKernel PottsThreeColorProof

theorem answer : Challenge.frozen := by
  have hb_eq : (1 : ℚ) + (1 / 872 : ℚ) = bRat := by unfold bRat; norm_num
  have hb_pos : (0 : ℚ) < 1 + (1 / 872 : ℚ) := by norm_num
  have hZne : Z_fk 2400 3 (1 / 872) ≠ 0 := Z_fk_three_ne_zero 2400 hb_pos
  have hZeq : Z_potts 2400 3 (1 / 872) = Z_fk 2400 3 (1 / 872) :=
    Z_potts_eq_Z_fk 2400 3 (1 / 872)
  have htau_xy_eq : tauPotts 2400 3 (1 / 872) (vx 2400) (vy 2400) =
      tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) :=
    tauPotts_eq_tauFK 2400 3 (by norm_num) (1 / 872) hZne _ _
  have htau_W_eq : ∀ w ∈ W 2400,
      tauPotts 2400 3 (1 / 872) (vx 2400) w = tauFK 2400 3 (1 / 872) (vx 2400) w ∧
      tauPotts 2400 3 (1 / 872) w (vy 2400) = tauFK 2400 3 (1 / 872) w (vy 2400) := by
    intro w _
    exact ⟨tauPotts_eq_tauFK 2400 3 (by norm_num) (1 / 872) hZne _ _,
      tauPotts_eq_tauFK 2400 3 (by norm_num) (1 / 872) hZne _ _⟩
  -- Unpack `verify2400 = true` while keeping `buildPack` completely opaque via `generalize`!
  have hver := verify2400_eq_true
  unfold verify2400 at hver
  generalize hpk_def : buildPack initState (N + 1) 13 = pk at hver
  have ⟨hpk_ok, hverNums⟩ := verifyPack_elim pk hver
  have hspec := buildPack_spec 12 0 (N + 1) (by decide)
  have hpk_eq : buildPack (stateAt 0) (N + 1) (12 + 1) = pk := by
    rw [← hpk_def]
    congr 1
  rw [hpk_eq] at hspec
  rcases hspec with ⟨_, _, hpaLo, hpaHi, hpbLo, hpbHi, hpcLo, hpcHi, hpeLo, hpeHi, hcb⟩
  have hboundHi := hcb hpk_ok
  have hle_lo_hi : ∀ i,
      coeffA false i ≤ coeffA true i ∧ coeffB false i ≤ coeffB true i ∧
      coeffC false i ≤ coeffC true i ∧ coeffE false i ≤ coeffE true i := by
    intro i
    have hb := coeff_bounds_at i
    have hs := scaleRat_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (coeffA false i : ℚ) ≤ (coeffA true i : ℚ) :=
        le_of_mul_le_mul_left (hb.1.trans hb.2.1) hs
      exact_mod_cast this
    · have : (coeffB false i : ℚ) ≤ (coeffB true i : ℚ) :=
        le_of_mul_le_mul_left (hb.2.2.1.trans hb.2.2.2.1) hs
      exact_mod_cast this
    · have : (coeffC false i : ℚ) ≤ (coeffC true i : ℚ) :=
        le_of_mul_le_mul_left (hb.2.2.2.2.1.trans hb.2.2.2.2.2.1) hs
      exact_mod_cast this
    · have : (coeffE false i : ℚ) ≤ (coeffE true i : ℚ) :=
        le_of_mul_le_mul_left (hb.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2) hs
      exact_mod_cast this
  have hMlt : (N + 1) ^ 2 * boundCoeff ^ 3 < M := by
    unfold N boundCoeff M SHIFT
    rw [one_shiftLeft_eq]
    have h1 : (2401 : ℕ) ^ 2 < 2 ^ 24 := by decide
    have h2 : (2 ^ 344 : ℕ) ^ 3 = 2 ^ 1032 := by rw [← pow_mul]
    have h3 : 2 ^ 24 * 2 ^ 1032 < 2 ^ 1060 := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by decide)
    calc
      2401 ^ 2 * (2 ^ 344) ^ 3 = 2401 ^ 2 * 2 ^ 1032 := by rw [h2]
      _ < 2 ^ 24 * 2 ^ 1032 := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ < 2 ^ 1060 := h3
  have haLo_eq : coeffN pk.eLo pk.aLo pk.aLo =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        coeffE false i * coeffA false j * coeffA false (N - i - j) := by
    rw [coeffN_eq_kronecker, hpeLo, hpaLo]
    exact kronecker_triple_coeff N boundCoeff _ _ _
      (fun i hi => lt_of_le_of_lt (hle_lo_hi i).2.2.2 (by simpa using (hboundHi i (by omega)).2.2.2))
      (fun j hj => lt_of_le_of_lt (hle_lo_hi j).1 (by simpa using (hboundHi j (by omega)).1))
      (fun k hk => lt_of_le_of_lt (hle_lo_hi k).1 (by simpa using (hboundHi k (by omega)).1))
      hMlt
  have haHi_eq : coeffN pk.eHi pk.aHi pk.aHi =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        coeffE true i * coeffA true j * coeffA true (N - i - j) := by
    rw [coeffN_eq_kronecker, hpeHi, hpaHi]
    exact kronecker_triple_coeff N boundCoeff _ _ _
      (fun i hi => by simpa using (hboundHi i (by omega)).2.2.2)
      (fun j hj => by simpa using (hboundHi j (by omega)).1)
      (fun k hk => by simpa using (hboundHi k (by omega)).1)
      hMlt
  have hbLo_eq : coeffN pk.cLo pk.bLo pk.aLo =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        coeffC false i * coeffB false j * coeffA false (N - i - j) := by
    rw [coeffN_eq_kronecker, hpcLo, hpbLo, hpaLo]
    exact kronecker_triple_coeff N boundCoeff _ _ _
      (fun i hi => lt_of_le_of_lt (hle_lo_hi i).2.2.1 (by simpa using (hboundHi i (by omega)).2.2.1))
      (fun j hj => lt_of_le_of_lt (hle_lo_hi j).2.1 (by simpa using (hboundHi j (by omega)).2.1))
      (fun k hk => lt_of_le_of_lt (hle_lo_hi k).1 (by simpa using (hboundHi k (by omega)).1))
      hMlt
  have hbHi_eq : coeffN pk.cHi pk.bHi pk.aHi =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        coeffC true i * coeffB true j * coeffA true (N - i - j) := by
    rw [coeffN_eq_kronecker, hpcHi, hpbHi, hpaHi]
    exact kronecker_triple_coeff N boundCoeff _ _ _
      (fun i hi => by simpa using (hboundHi i (by omega)).2.2.1)
      (fun j hj => by simpa using (hboundHi j (by omega)).2.1)
      (fun k hk => by simpa using (hboundHi k (by omega)).1)
      hMlt
  have hcLo_eq : coeffN pk.bLo pk.bLo pk.bLo =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        coeffB false i * coeffB false j * coeffB false (N - i - j) := by
    rw [coeffN_eq_kronecker, hpbLo]
    exact kronecker_triple_coeff N boundCoeff _ _ _
      (fun i hi => lt_of_le_of_lt (hle_lo_hi i).2.1 (by simpa using (hboundHi i (by omega)).2.1))
      (fun j hj => lt_of_le_of_lt (hle_lo_hi j).2.1 (by simpa using (hboundHi j (by omega)).2.1))
      (fun k hk => lt_of_le_of_lt (hle_lo_hi k).2.1 (by simpa using (hboundHi k (by omega)).2.1))
      hMlt
  have hcHi_eq : coeffN pk.bHi pk.bHi pk.bHi =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        coeffB true i * coeffB true j * coeffB true (N - i - j) := by
    rw [coeffN_eq_kronecker, hpbHi]
    exact kronecker_triple_coeff N boundCoeff _ _ _
      (fun i hi => by simpa using (hboundHi i (by omega)).2.1)
      (fun j hj => by simpa using (hboundHi j (by omega)).2.1)
      (fun k hk => by simpa using (hboundHi k (by omega)).2.1)
      hMlt
  have hN_eq : N = 2400 := rfl
  set C0 : ℚ := (250 : ℚ) ^ 2400 / scaleRat ^ 3
  have hC0_pos : 0 < C0 := div_pos (pow_pos (by norm_num) 2400) (pow_pos scaleRat_pos 3)
  set A := C0 * A_sum bRat 2400
  set B := C0 * B_sum bRat 2400
  set C := C0 * C_sum bRat 2400
  have hA_enc : ((coeffN pk.eLo pk.aLo pk.aLo : ℕ) : ℚ) ≤ A ∧
      A ≤ ((coeffN pk.eHi pk.aHi pk.aHi : ℕ) : ℚ) := by
    have h := triple_sum_enclose N 3 0 0 scaleRat scaleRat_pos (coeffE false) (coeffE true)
      (coeffA false) (coeffA true) (coeffA false) (coeffA true)
      (fun i => ⟨(coeff_bounds_at i).2.2.2.2.2.2.1, (coeff_bounds_at i).2.2.2.2.2.2.2⟩)
      (fun i => ⟨(coeff_bounds_at i).1, (coeff_bounds_at i).2.1⟩)
      (fun i => ⟨(coeff_bounds_at i).1, (coeff_bounds_at i).2.1⟩)
    rw [← haLo_eq, ← haHi_eq, hN_eq] at h
    have hs3 : (0 : ℚ) < scaleRat ^ 3 := pow_pos scaleRat_pos 3
    constructor
    · change _ ≤ (250 : ℚ) ^ 2400 / scaleRat ^ 3 * A_sum bRat 2400
      rw [div_mul_eq_mul_div, le_div_iff₀ hs3, mul_comm]; exact h.1
    · change (250 : ℚ) ^ 2400 / scaleRat ^ 3 * A_sum bRat 2400 ≤ _
      rw [div_mul_eq_mul_div, div_le_iff₀ hs3, mul_comm _ (scaleRat ^ 3)]; exact h.2
  have hB_enc : ((coeffN pk.cLo pk.bLo pk.aLo : ℕ) : ℚ) ≤ B ∧
      B ≤ ((coeffN pk.cHi pk.bHi pk.aHi : ℕ) : ℚ) := by
    have h := triple_sum_enclose N 2 1 0 scaleRat scaleRat_pos (coeffC false) (coeffC true)
      (coeffB false) (coeffB true) (coeffA false) (coeffA true)
      (fun i => ⟨(coeff_bounds_at i).2.2.2.2.1, (coeff_bounds_at i).2.2.2.2.2.1⟩)
      (fun i => ⟨(coeff_bounds_at i).2.2.1, (coeff_bounds_at i).2.2.2.1⟩)
      (fun i => ⟨(coeff_bounds_at i).1, (coeff_bounds_at i).2.1⟩)
    rw [← hbLo_eq, ← hbHi_eq, hN_eq] at h
    have hs3 : (0 : ℚ) < scaleRat ^ 3 := pow_pos scaleRat_pos 3
    constructor
    · change _ ≤ (250 : ℚ) ^ 2400 / scaleRat ^ 3 * B_sum bRat 2400
      rw [div_mul_eq_mul_div, le_div_iff₀ hs3, mul_comm]; exact h.1
    · change (250 : ℚ) ^ 2400 / scaleRat ^ 3 * B_sum bRat 2400 ≤ _
      rw [div_mul_eq_mul_div, div_le_iff₀ hs3, mul_comm _ (scaleRat ^ 3)]; exact h.2
  have hC_enc : ((coeffN pk.bLo pk.bLo pk.bLo : ℕ) : ℚ) ≤ C ∧
      C ≤ ((coeffN pk.bHi pk.bHi pk.bHi : ℕ) : ℚ) := by
    have h := triple_sum_enclose N 1 1 1 scaleRat scaleRat_pos (coeffB false) (coeffB true)
      (coeffB false) (coeffB true) (coeffB false) (coeffB true)
      (fun i => ⟨(coeff_bounds_at i).2.2.1, (coeff_bounds_at i).2.2.2.1⟩)
      (fun i => ⟨(coeff_bounds_at i).2.2.1, (coeff_bounds_at i).2.2.2.1⟩)
      (fun i => ⟨(coeff_bounds_at i).2.2.1, (coeff_bounds_at i).2.2.2.1⟩)
    rw [← hcLo_eq, ← hcHi_eq, hN_eq] at h
    have hs3 : (0 : ℚ) < scaleRat ^ 3 := pow_pos scaleRat_pos 3
    constructor
    · change _ ≤ (250 : ℚ) ^ 2400 / scaleRat ^ 3 * C_sum bRat 2400
      rw [div_mul_eq_mul_div, le_div_iff₀ hs3, mul_comm]; exact h.1
    · change (250 : ℚ) ^ 2400 / scaleRat ^ 3 * C_sum bRat 2400 ≤ _
      rw [div_mul_eq_mul_div, div_le_iff₀ hs3, mul_comm _ (scaleRat ^ 3)]; exact h.2
  have hA_pos : 0 < A := mul_pos hC0_pos (histSum_pos (by unfold bRat; norm_num) 2400 3 0 0)
  have hB_pos : 0 < B := mul_pos hC0_pos (histSum_pos (by unfold bRat; norm_num) 2400 2 1 0)
  have hC_pos : 0 < C := mul_pos hC0_pos (histSum_pos (by unfold bRat; norm_num) 2400 1 1 1)
  have ⟨hXSYD_pos, hratio_lo, hratio_hi⟩ := verifyNums_sound _ _ _ _ _ _ hverNums A B C
    hA_pos hB_pos hC_pos hA_enc hB_enc hC_enc
  set S := A + 2 * B
  set D := 2 * B + C
  set X := A - B
  set Y := B - C
  have hS_pos : 0 < S := by linarith
  have hD_pos : 0 < D := by linarith
  have hSD_pos : 0 < S ^ 2 + 2 * D ^ 2 :=
    add_pos (sq_pos_of_pos hS_pos) (mul_pos (by norm_num) (sq_pos_of_pos hD_pos))
  have hden0 : (A_sum bRat 2400 + 2 * B_sum bRat 2400) ^ 2 +
      2 * (2 * B_sum bRat 2400 + C_sum bRat 2400) ^ 2 ≠ 0 := by
    have h1 : 0 < A_sum bRat 2400 := histSum_pos (by unfold bRat; norm_num) 2400 3 0 0
    have h2 : 0 < B_sum bRat 2400 := histSum_pos (by unfold bRat; norm_num) 2400 2 1 0
    have h3 : 0 < C_sum bRat 2400 := histSum_pos (by unfold bRat; norm_num) 2400 1 1 1
    have hS0 : 0 < A_sum bRat 2400 + 2 * B_sum bRat 2400 := by linarith
    have hD0 : 0 < 2 * B_sum bRat 2400 + C_sum bRat 2400 := by linarith
    exact ne_of_gt (add_pos (sq_pos_of_pos hS0) (mul_pos (by norm_num) (sq_pos_of_pos hD0)))
  have htau_xy_val : tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) =
      (X ^ 2 + 2 * Y ^ 2) / (S ^ 2 + 2 * D ^ 2) := by
    rw [← htau_xy_eq, tauPotts_xy_formula 2400 hb_pos]
    dsimp only [S, D, X, Y, A, B, C]
    rw [hb_eq]
    exact scale_xy_inv C0 (A_sum bRat 2400) (B_sum bRat 2400) (C_sum bRat 2400)
      (ne_of_gt hC0_pos) hden0
  have htau_cross_val : ∀ w ∈ W 2400,
      tauFK 2400 3 (1 / 872) (vx 2400) w = (X * S + Y * D) / (S ^ 2 + 2 * D ^ 2) ∧
      tauFK 2400 3 (1 / 872) w (vy 2400) = (X * S + Y * D) / (S ^ 2 + 2 * D ^ 2) := by
    intro w hw
    have h1 := htau_W_eq w hw
    have h2 := tauPotts_cross_formula 2400 hb_pos w hw
    constructor
    · rw [← h1.1, h2.1, hb_eq]
      exact scale_cross_inv C0 (A_sum bRat 2400) (B_sum bRat 2400) (C_sum bRat 2400)
        (ne_of_gt hC0_pos) hden0
    · rw [← h1.2, h2.2, hb_eq]
      exact scale_cross_inv C0 (A_sum bRat 2400) (B_sum bRat 2400) (C_sum bRat 2400)
        (ne_of_gt hC0_pos) hden0
  have hsumW :
      (∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w * tauFK 2400 3 (1 / 872) w (vy 2400)) =
        2 * ((X * S + Y * D) / (S ^ 2 + 2 * D ^ 2)) ^ 2 := by
    have hu := htau_cross_val (vu 2400) (by simp [W])
    have hv := htau_cross_val (vv 2400) (by simp [W])
    unfold W
    rw [Finset.sum_pair (by unfold vu vv; simp), hu.1, hu.2, hv.1, hv.2]
    ring
  have hratio_eq :
      tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) /
          (∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w *
            tauFK 2400 3 (1 / 872) w (vy 2400)) =
        ((X ^ 2 + 2 * Y ^ 2) * (S ^ 2 + 2 * D ^ 2)) / (2 * (X * S + Y * D) ^ 2) := by
    rw [htau_xy_val, hsumW]
    have h1 : S ^ 2 + 2 * D ^ 2 ≠ 0 := ne_of_gt hSD_pos
    have h2 : X * S + Y * D ≠ 0 := ne_of_gt hXSYD_pos
    field_simp [h1, h2]
  have hsumW_pos : 0 < ∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w *
      tauFK 2400 3 (1 / 872) w (vy 2400) := by
    rw [hsumW]
    exact mul_pos (by norm_num) (sq_pos_of_pos (div_pos hXSYD_pos hSD_pos))
  have hstrict : tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) >
      ∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w * tauFK 2400 3 (1 / 872) w (vy 2400) := by
    have hgt1 : (1 : ℚ) < tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) /
        (∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w *
          tauFK 2400 3 (1 / 872) w (vy 2400)) := by
      rw [hratio_eq]; linarith
    exact (one_lt_div hsumW_pos).mp hgt1
  refine ⟨card_V 2400, separates_G 2400, reachable_G 2400 (by decide), card_W 2400,
    hZne, hZeq, htau_xy_eq, htau_W_eq, hstrict, ?_, ?_⟩
  · rw [hratio_eq]; exact hratio_lo
  · rw [hratio_eq]; exact hratio_hi

end Solution

