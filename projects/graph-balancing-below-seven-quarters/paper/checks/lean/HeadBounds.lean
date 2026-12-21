import RemapBounds

namespace GraphBalancing

theorem h_active {x : ℚ} (hy : 0 < h x) : lo < x ∧ 2 * t < h x := by
  have hx : lo < x := by
    by_contra hn
    have hle := le_of_not_gt hn
    rw [h, ite_eq_left hle] at hy
    exact (lt_irrefl 0) hy
  refine ⟨hx, ?_⟩
  unfold h
  split_ifs <;> norm_num [lo, hi, t, half, s] at * <;> linarith

theorem h_top {x : ℚ} (hx : hi ≤ x) : h x = 1 := by
  unfold h
  split_ifs <;> norm_num [lo, hi, half, s, t] at * <;> linarith

theorem h_high_slope {x : ℚ} (hx : half + s < x) (hx' : x < hi) :
    h x = 2 * x - half - s / 2 := by
  unfold h
  split_ifs <;> norm_num [lo, hi, half, s, t] at * <;> linarith

theorem big_high_excess {w x : ℚ} (hx : half ≤ x) : big w x - x ≤ 1 / 4 + t := by
  have hb := big_le_h (w := w) hx
  unfold h at hb
  split_ifs at hb <;> norm_num [lo, hi, half, t, s] at * <;> linarith

theorem h_head_charge {w x : ℚ} (hw : 0 ≤ w ∧ w ≤ 1) (hy : 0 < h x) :
    w * (1 - x) + h x / 2 ≤ 1 / 2 + w / 4 + t := by
  have hwt := mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ t by norm_num [t])
  unfold h at hy ⊢
  split_ifs at hy ⊢ with h₁ h₂ h₃ h₄
  · exact False.elim ((lt_irrefl 0) hy)
  · have hx := mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ 3 / 4 - x by norm_num [half, s] at *; linarith)
    norm_num [half, s, t] at *
    linarith
  · have hx := mul_nonneg hw.1 (show 0 ≤ x - (half - s) by linarith)
    have hs := mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ s by norm_num [s])
    norm_num [half, s, t] at *
    linarith
  · have hx := mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ 3 / 4 - x by norm_num [hi, t] at *; linarith)
    norm_num [half, s, t] at *
    linarith
  · have hx := mul_nonneg hw.1 (show 0 ≤ x - hi by linarith)
    norm_num [hi, t] at *
    linarith

theorem big_head_charge {w x : ℚ} (hw : 0 ≤ w ∧ w ≤ 1) (hy : 0 < big w x) :
    w * (1 - x) + big w x / 2 ≤ 1 / 2 + w / 4 + t := by
  by_cases hx : half ≤ x
  · have hb := big_le_h (w := w) hx
    linarith [h_head_charge hw (hy.trans_le hb)]
  · rw [big, ite_eq_right hx] at hy ⊢
    rcases max_choice (h x) (1 - 2 * w * (1 - x) - kappa * (half - x)) with he | he
    · rw [he] at hy ⊢
      exact h_head_charge hw hy
    · rw [he]
      norm_num [half, kappa, t] at *
      linarith [hw.1]

theorem h_head_below_top {w x : ℚ} (hw : w ≤ 1) (hx : x ≤ 1) (hhi : x < hi) (hy : 0 < h x) :
    -(s : ℚ) ≤ 3 / 4 - w * (1 - x) - h x / 2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hx)
  unfold h at hy ⊢
  split_ifs at hy ⊢ <;> norm_num [lo, hi, half, s, t] at * <;> linarith

theorem h_high_head_spare {w x : ℚ} (hw : w ≤ 1) (hx : half + s < x) (hhi : x < hi) :
    (1 - w) / 4 + s / 4 ≤ 3 / 4 - w * (1 - x) - h x / 2 := by
  rw [h_high_slope hx hhi]
  have hp := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 3 / 4 - x by norm_num [hi, t] at *; linarith)
  norm_num [half] at *
  linarith

theorem h_heavy_tail_credit {w x : ℚ} (hw : (9 / 10 : ℚ) ≤ w) (hx : 0 ≤ x) (hy : 0 < h x) :
    h x / 2 - w * x ≤ -(175 / 1000) + t := by
  have hp := mul_nonneg (sub_nonneg.mpr hw) hx
  unfold h at hy ⊢
  split_ifs at hy ⊢ <;> norm_num [lo, hi, half, t, s] at * <;> linarith

/-- A single medium job cannot cross the first slot with the heavy job
if its compatible fraction lies in this range. -/
theorem medium_le_h_complement {w x p : ℚ} (hw : smallCut ≤ w) (hw' : w ≤ half)
    (hx : 0 ≤ x) (hp : half - s ≤ p) (hp' : p < hi) (hxp : x ≤ p) : medium w x ≤ h p := by
  have ht : ¬ 19 / 20 ≤ x := by norm_num [hi, t] at *; linarith
  by_cases hc : p ≤ half + s
  · have hph : h p = half := by
      unfold h
      split_ifs <;> norm_num [lo, hi, half, s, t] at * <;> linarith
    rw [hph]
    by_cases hl : x < half - s
    · have h := medium_low_loss hw hw' hx hl
      norm_num [half, s] at *
      linarith
    · have hb : |x - half| ≤ s := abs_le.mpr ⟨by linarith [le_of_not_gt hl], by linarith⟩
      have hn : ¬ x ≤ 1 / 20 := by norm_num [half, s] at *; linarith
      rw [medium, ite_eq_right hn, ite_eq_right ht, ite_eq_left hb]
  · have hpHigh := lt_of_not_ge hc
    rw [h_high_slope hpHigh hp']
    have hb := bias_range hw hw'
    have ha := mul_nonneg hb.1 (sub_nonneg.mpr hxp)
    have hd := mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ p - half by norm_num [s] at hpHigh; linarith)
    unfold medium
    simp only [ht, ite_false]
    split_ifs <;> norm_num [half, s, kappa] at * <;> linarith

#print axioms h_active
#print axioms big_head_charge
#print axioms h_head_below_top
#print axioms h_high_head_spare
#print axioms h_heavy_tail_credit
#print axioms medium_le_h_complement

end GraphBalancing
