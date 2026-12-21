import Remap

namespace GraphBalancing

theorem big_le_cap {w x : ℚ} (hx : half ≤ x) :
    big w x ≤ 2 * w * x + kappa * (x - half) := by
  rw [big, ite_eq_left hx]
  exact min_le_right _ _

theorem big_le_h {w x : ℚ} (hx : half ≤ x) : big w x ≤ h x := by
  rw [big, ite_eq_left hx]
  exact min_le_left _ _

theorem big_central {w x : ℚ} (hw : half ≤ w) (hl : half - s ≤ x) (hh : x ≤ half + s) :
    big w x = half := by
  have hhx : h x = half := by
    unfold h
    split_ifs <;> norm_num [lo, hi, t, half, s] at * <;> linarith
  have hx0 : 0 ≤ x := by norm_num [half, s] at hl; linarith
  have hx1 : 0 ≤ 1 - x := by norm_num [half, s] at hh; linarith
  have h₂ : 1 ≤ 2 * w := by norm_num [half] at hw; linarith
  have ha := mul_le_mul_of_nonneg_right h₂ hx0
  have hb := mul_le_mul_of_nonneg_right h₂ hx1
  unfold big
  rw [hhx]
  split_ifs with hxh
  · apply min_eq_left
    norm_num [kappa, half] at *
    linarith
  · apply max_eq_left
    norm_num [kappa, half] at *
    linarith

theorem big_low_loss {w x : ℚ} (hw : half ≤ w) (hx : x < half - s) (hy : 0 < big w x) :
    big w x ≤ x - kappa * (half - x) := by
  have hxhalf : ¬ half ≤ x := by norm_num [half, s] at *; linarith
  have hcap : 1 - 2 * w * (1 - x) - kappa * (half - x) ≤ x - kappa * (half - x) := by
    have h₂ : 1 ≤ 2 * w := by norm_num [half] at hw; linarith
    have hx₁ : 0 ≤ 1 - x := by norm_num [half, s] at hx; linarith
    have hmul := mul_le_mul_of_nonneg_right h₂ hx₁
    linarith
  rw [big, ite_eq_right hxhalf] at hy ⊢
  by_cases hh : x ≤ lo
  · have hhx : h x = 0 := by simp [h, hh]
    rw [hhx] at hy ⊢
    rcases max_choice 0 (1 - 2 * w * (1 - x) - kappa * (half - x)) with hEq | hEq
    · rw [hEq] at hy
      exact False.elim ((lt_irrefl 0) hy)
    · rw [hEq]
      exact hcap
  · have hhx : h x = 2 * x - half + s / 2 := by simp [h, hh, hx]
    rw [hhx]
    apply max_le _ hcap
    norm_num [half, s, kappa] at *
    linarith

theorem big_pos_fraction {w x : ℚ} (hw : half ≤ w) (hy : 0 < big w x) : kappa / 4 < x := by
  by_contra hn
  have hx := le_of_not_gt hn
  have hh : x < half - s := by norm_num [half, s, kappa] at *; linarith
  have h := big_low_loss hw hh hy
  norm_num [kappa, half] at *
  linarith

theorem big_high_gain {w x : ℚ} (hw : half ≤ w) (hx : half + s < x) (hx₁ : x ≤ 1) :
    x ≤ big w x := by
  have hh : half ≤ x := by norm_num [half, s] at *; linarith
  have hh₀ : ¬ x ≤ lo := by norm_num [half, s, lo, t] at *; linarith
  have hh₁ : ¬ x < half - s := by norm_num [half, s] at *; linarith
  rw [big, ite_eq_left hh]
  apply le_min
  · simp only [h, hh₀, hh₁, hx.not_ge, ite_false]
    split_ifs <;> norm_num [half, s] at * <;> linarith
  · have h₂ : 1 ≤ 2 * w := by norm_num [half] at hw; linarith
    have hx₀ : 0 ≤ x := by norm_num [half] at hh; linarith
    have hm := mul_le_mul_of_nonneg_right h₂ hx₀
    norm_num [half, kappa] at *
    linarith

theorem big_eq_h_of_heavy {w x : ℚ} (hw : (3 / 4 : ℚ) ≤ w) (hx : 0 ≤ x ∧ x ≤ 1) :
    big w x = h x := by
  have hw' : half ≤ w := by norm_num [half] at *; linarith
  have H (a : ℚ) (ha : half ≤ a) (ha₁ : a ≤ 1) : big w a = h a := by
    rw [big, ite_eq_left ha]
    apply min_eq_left
    have h₂ : (3 / 2 : ℚ) ≤ 2 * w := by linarith
    have ha₀ : 0 ≤ a := by norm_num [half] at ha; linarith
    have hm := mul_le_mul_of_nonneg_right h₂ ha₀
    unfold h
    split_ifs <;> norm_num [lo, hi, t, half, kappa, s] at * <;> linarith
  by_cases hh : half ≤ x
  · exact H x hh hx.2
  · have hh' : half ≤ 1 - x := by norm_num [half] at *; linarith
    have H' := H (1 - x) hh' (by linarith [hx.1])
    rw [big_compl hw', h_compl] at H'
    linarith

theorem big_upper_error {w x : ℚ} (hw : half ≤ w) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 < big w x) :
    big w x / 2 - w * x ≤
      if half + s < x then kappa / 4 else if half - s ≤ x then s / 2 else 0 := by
  have hp := mul_nonneg (sub_nonneg.mpr hw) hx.1
  split_ifs with hh hc
  · have hh' : half ≤ x := by norm_num [half, s] at *; linarith
    have h := big_le_cap (w := w) hh'
    norm_num [half, kappa] at *
    linarith [hx.2]
  · rw [big_central hw hc (le_of_not_gt hh)]
    norm_num [half, s] at *
    linarith
  · have hc' := lt_of_not_ge hc
    have h := big_low_loss hw hc' hy
    norm_num [half, kappa, s] at *
    linarith

theorem big_small_charge {w x : ℚ} (hw : half ≤ w) (hx : 0 ≤ x) (hy : 0 < big w x) :
    smallCut * big w x ≤ w * x := by
  have hmul := mul_nonneg (sub_nonneg.mpr hw) hx
  by_cases h₁ : half + s < x
  · have hh : half ≤ x := by norm_num [half, s] at *; linarith
    have h := big_le_cap (w := w) hh
    norm_num [smallCut, half, kappa] at *
    linarith
  · by_cases h₂ : half - s ≤ x
    · rw [big_central hw h₂ (le_of_not_gt h₁)]
      norm_num [smallCut, half, s] at *
      linarith
    · have hlo := big_low_loss hw (lt_of_not_ge h₂) hy
      norm_num [smallCut, half, kappa, s] at *
      linarith

theorem medium_pos_length {w x : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half) (hy : 0 < medium w x) :
    (48 / 1000 : ℚ) < medium w x := by
  have hb := bias_range hw hw'
  unfold medium at hy ⊢
  split_ifs at hy ⊢ with hx hx' hBand
  · exact False.elim ((lt_irrefl 0) hy)
  · norm_num
  · norm_num [half]
  · have hn := mul_nonneg hb.1 (show 0 ≤ x by linarith)
    norm_num [half, kappa] at *
    linarith

theorem medium_low_loss {w x : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half)
    (hx : 0 ≤ x) (hl : x < half - s) : medium w x ≤ x := by
  have hb := bias_range hw hw'
  have hxh : x - half < 0 := by norm_num [half, s] at *; linarith
  have hB : ¬ |x - half| ≤ s := by rw [abs_of_neg hxh]; linarith
  have hn := mul_nonpos_of_nonneg_of_nonpos hb.1 hxh.le
  unfold medium
  simp only [hB, ite_false]
  split_ifs <;> norm_num [half, s] at * <;> linarith

theorem medium_mid_error {w x : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half)
    (hx : 0 ≤ x) (hh : x < 19 / 20) : medium w x - x ≤ kappa / 2 := by
  have hb := bias_range hw hw'
  have hmul := mul_nonneg hb.1 (show 0 ≤ 1 - x by linarith)
  unfold medium
  simp only [hh.not_ge, ite_false]
  split_ifs with hl hc
  · norm_num [kappa] at *; linarith
  · have hB := (abs_le.mp hc).1
    norm_num [half, kappa, s] at *
    linarith
  · norm_num [half, kappa] at *
    linarith

theorem medium_top_error {w x : ℚ} (hx : 19 / 20 ≤ x) :
    medium w x - x ≤ 1 / 20 := by
  have hn : ¬ x ≤ 1 / 20 := by linarith
  rw [medium, ite_eq_right hn, ite_eq_left hx]
  linarith

theorem medium_small_charge {w x : ℚ} (hw : smallCut ≤ w) (hx : 0 ≤ x)
    (ht : x < 19 / 20) : smallCut * medium w x ≤ w * x +
      (if |x - half| ≤ s then smallCut * s else 0) := by
  have hwx := mul_nonneg (sub_nonneg.mpr hw) hx
  have hdiff := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ half by norm_num [half])
  unfold medium
  simp only [ht.not_ge, ite_false]
  by_cases hc : |x - half| ≤ s
  · simp only [hc, ite_true]
    have hb := (abs_le.mp hc).1
    by_cases hlow : x ≤ 1 / 20
    · rw [ite_eq_left hlow]
      norm_num [smallCut, half, s] at *
      linarith
    · rw [ite_eq_right hlow]
      norm_num [smallCut, half, s] at *
      linarith
  · simp only [hc, ite_false]
    split_ifs
    · norm_num [smallCut] at *
      linarith
    · norm_num [smallCut, bias, kappa, half] at *
      linarith

theorem medium_critical_error {w x : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half)
    (ht : x < 19 / 20) (hy : 0 < medium w x) : medium w x - x ≤ bias w * (x - half) +
      (if |x - half| ≤ s then 2 * s else 0) := by
  have hb := bias_range hw hw'
  unfold medium at hy ⊢
  simp only [ht.not_ge, ite_false] at hy ⊢
  by_cases hl : x ≤ 1 / 20
  · rw [ite_eq_left hl] at hy
    exact False.elim ((lt_irrefl 0) hy)
  · simp only [hl, ite_false] at hy ⊢
    split_ifs with hc
    · have h₁ := (abs_le.mp hc).1
      have hp := mul_nonneg hb.1 (show 0 ≤ x - half + s by linarith)
      norm_num [kappa, s, half] at *
      linarith
    · linarith

theorem big_critical_error {w x : ℚ} (hw : half ≤ w) (hx : 0 ≤ x) (hy : 0 < big w x) :
    big w x - 2 * w * x ≤ kappa * (2 * w * x - half) +
      (if |x - half| ≤ s then 2 * s else 0) := by
  have hp := mul_nonneg (sub_nonneg.mpr hw) hx
  by_cases hc : |x - half| ≤ s
  · obtain ⟨hl, hh⟩ := abs_le.mp hc
    have h := big_central hw (by linarith : half - s ≤ x) (by linarith : x ≤ half + s)
    rw [h, ite_eq_left hc]
    norm_num [half, kappa, s] at *
    linarith
  · rw [ite_eq_right hc, add_zero]
    by_cases hh : half ≤ x
    · have h := big_le_cap (w := w) hh
      norm_num [half, kappa] at *
      linarith
    · have hn : x - half < 0 := by linarith [lt_of_not_ge hh]
      have hc' : x < half - s := by rw [abs_of_neg hn] at hc; linarith
      have h := big_low_loss hw hc' hy
      norm_num [half, kappa] at *
      linarith

#print axioms big_low_loss
#print axioms big_eq_h_of_heavy
#print axioms big_upper_error
#print axioms big_small_charge
#print axioms medium_pos_length
#print axioms medium_low_loss
#print axioms medium_mid_error
#print axioms medium_top_error
#print axioms medium_small_charge
#print axioms medium_critical_error
#print axioms big_critical_error

end GraphBalancing
