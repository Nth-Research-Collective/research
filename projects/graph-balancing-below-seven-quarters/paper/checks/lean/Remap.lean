import Normalize
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GraphBalancing

def half : ℚ := 1 / 2
def smallCut : ℚ := 49 / 100
def kappa : ℚ := 3 / 1000
def t : ℚ := 35 / 100000
def s : ℚ := 5 / 100000000
def lo : ℚ := 1 / 4 + t
def hi : ℚ := 3 / 4 - t

def h (x : ℚ) : ℚ :=
  if x ≤ lo then 0
  else if x < half - s then 2 * x - half + s / 2
  else if x ≤ half + s then half
  else if x < hi then 2 * x - half - s / 2
  else 1

def big (w x : ℚ) : ℚ :=
  if half ≤ x then min (h x) (2 * w * x + kappa * (x - half))
  else max (h x) (1 - 2 * w * (1 - x) - kappa * (half - x))

def bias (w : ℚ) : ℚ := 100 * kappa * (w - smallCut)

def medium (w x : ℚ) : ℚ :=
  if x ≤ 1 / 20 then 0
  else if 19 / 20 ≤ x then 1
  else if |x - half| ≤ s then half
  else x + bias w * (x - half)

def remap (w x : ℚ) : ℚ :=
  if half < w then big w x
  else if smallCut < w then medium w x
  else x

theorem h_range (x : ℚ) : 0 ≤ h x ∧ h x ≤ 1 := by
  unfold h
  split_ifs <;> norm_num [lo, hi, t, half, s] at * <;> constructor <;> linarith

theorem h_compl (x : ℚ) : h (1 - x) = 1 - h x := by
  unfold h
  split_ifs <;> norm_num [lo, hi, t, half, s] at * <;> linarith

theorem h_half : h half = half := by norm_num [h, lo, t, half, s]

theorem big_range {w x : ℚ} (hw : 0 ≤ w) (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ big w x ∧ big w x ≤ 1 := by
  have hk : 0 ≤ kappa := by norm_num [kappa]
  have hr := h_range x
  unfold big
  split_ifs with hxh
  · have hcap := add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hw) hx.1)
      (mul_nonneg hk (sub_nonneg.mpr hxh))
    exact ⟨le_min hr.1 hcap, (min_le_left _ _).trans hr.2⟩
  · have ha := mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hw) (sub_nonneg.mpr hx.2)
    have hb := mul_nonneg hk (sub_nonneg.mpr (le_of_not_ge hxh))
    exact ⟨hr.1.trans (le_max_left _ _), max_le hr.2 (by linarith)⟩

theorem big_half {w : ℚ} (hw : half ≤ w) : big w half = half := by
  simp only [big, le_refl, ite_true, h_half, sub_self, mul_zero, add_zero]
  apply min_eq_left
  rw [show 2 * w * half = w by unfold half; ring]
  exact hw

private theorem one_sub_max (a b : ℚ) : 1 - max a b = min (1 - a) (1 - b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right (by linarith)]
  · rw [max_eq_left hba, min_eq_left (by linarith)]

private theorem one_sub_min (a b : ℚ) : 1 - min a b = max (1 - a) (1 - b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (by linarith)]
  · rw [min_eq_right hba, max_eq_right (by linarith)]

theorem big_compl {w : ℚ} (hw : half ≤ w) (x : ℚ) : big w (1 - x) = 1 - big w x := by
  rcases lt_trichotomy x half with hx | hx | hx
  · have hs : half ≤ 1 - x := by unfold half at *; linarith
    rw [big, big, ite_eq_left hs, ite_eq_right (not_le_of_gt hx), h_compl, one_sub_max]
    congr 1
    unfold half
    ring
  · subst x
    rw [show 1 - half = half by norm_num [half], big_half hw]
    norm_num [half]
  · have hs : ¬ half ≤ 1 - x := by unfold half at *; linarith
    rw [big, big, ite_eq_right hs, ite_eq_left hx.le, h_compl, one_sub_min]
    congr 1
    unfold half
    ring

theorem bias_range {w : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half) :
    0 ≤ bias w ∧ bias w ≤ kappa := by
  norm_num [bias, kappa, smallCut, half] at *
  constructor <;> linarith

theorem medium_range {w x : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half) :
    0 ≤ medium w x ∧ medium w x ≤ 1 := by
  have hB := bias_range hw hw'
  unfold medium
  split_ifs with hx hx' hb
  · norm_num
  · norm_num
  · norm_num [half]
  · have h₁ := mul_nonneg hB.1 (show 0 ≤ x by linarith)
    have h₂ := mul_nonneg hB.1 (show 0 ≤ 1 - x by linarith)
    norm_num [half, kappa] at *
    constructor <;> linarith

theorem medium_compl (w x : ℚ) : medium w (1 - x) = 1 - medium w x := by
  have hh : |1 - x - half| = |x - half| := by
    rw [show 1 - x - half = -(x - half) by unfold half; ring, abs_neg]
  unfold medium
  rw [hh]
  split_ifs <;> norm_num [half] at * <;> linarith

theorem remap_range {w x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ remap w x ∧ remap w x ≤ 1 := by
  unfold remap
  split_ifs with hw hw'
  · exact big_range (show 0 ≤ w from (by norm_num [half] : 0 ≤ half).trans hw.le) hx
  · exact medium_range hw'.le (le_of_not_gt hw)
  · exact hx

theorem remap_compl (w x : ℚ) : remap w (1 - x) = 1 - remap w x := by
  unfold remap
  split_ifs with hw hw'
  · exact big_compl hw.le x
  · exact medium_compl w x
  · rfl

@[simp] theorem remap_zero (w : ℚ) : remap w 0 = 0 := by
  unfold remap
  split_ifs with hw hw'
  · simp only [big, show ¬half ≤ 0 by norm_num [half], ite_false]
    rw [show h 0 = 0 by norm_num [h, lo, t]]
    exact max_eq_left (by norm_num [half, kappa] at *; linarith)
  · norm_num [medium]
  · rfl

@[simp] theorem remap_one (w : ℚ) : remap w 1 = 1 := by
  simpa using remap_compl w 0

#print axioms remap_range
#print axioms remap_compl
#print axioms remap_one

end GraphBalancing
