import OneBigSlot

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

def mediumUnder (w y : ι → ℚ) (m : ℚ) : ℚ := ∑ i, if smallCut < w i ∧ w i < m then y i else 0

local notation "Y" => newLen w x
local notation "z" => cut w Y half
local notation "c" => cut w Y smallCut
local notation "m₁" => peak w Y 1
local notation "T₀" => tailCost w Y smallCut

theorem mediumUnder_eq {v : ι → ℚ} {m : ℚ} (hm : smallCut < m) :
    mediumUnder w v m = cut w v smallCut - mass w v m := by
  unfold mediumUnder cut mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : smallCut < w i
  · by_cases him : w i < m
    · simp [hi, him, not_le.mpr him]
    · simp [hi, him, le_of_not_gt him]
  · have hm' : w i < m := (le_of_not_gt hi).trans_lt hm
    simp [hi, not_le.mpr hm']

theorem medium_peak_range (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c) :
    smallCut < m₁ ∧ m₁ ≤ half := by
  have h := len_nonneg L
  exact ⟨(cut_iff h (b := smallCut) (by norm_num [smallCut])).mpr (by simpa using hc),
    peak_le_of_cut_le (w := w) h (k := 1) (b := half) (by norm_num [half]) (by simpa using hz)⟩

theorem medium_under_lt_overhang (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c) :
    mediumUnder w Y m₁ < c - 1 := by
  have hm := (medium_peak_range L hz hc).1
  have hmass := (threshold_iff (len_nonneg L) (k := 1) (q := m₁)
    ((by norm_num [smallCut] : 0 < smallCut).trans hm)).mp le_rfl
  rw [mediumUnder_eq hm]
  norm_num at hmass
  linarith

private theorem medium_cost_split (L : LocalLP w x) {m : ℚ} (hm' : m ≤ half) :
    m * (c - z) - (m - smallCut) * mediumUnder w Y m ≤ tail w x - T₀ := by
  unfold cut mediumUnder tail tailCost remaining
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : smallCut < w i
  · by_cases hb : half < w i
    · have hl : ¬ w i < m := not_lt_of_ge (hm'.trans hb.le)
      simp [hi, hb, hl, not_le.mpr hi, not_le.mpr hb]
    · by_cases hl : w i < m
      · simp [hi, hb, hl, not_le.mpr hi, le_of_not_gt hb]
        have h := mul_le_mul_of_nonneg_right hi.le (len_nonneg L i)
        linarith
      · simp [hi, hb, hl, not_le.mpr hi, le_of_not_gt hb]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt hl) (len_nonneg L i)
  · have hl := le_of_not_gt hi
    have hh := hl.trans (by norm_num [smallCut, half] : smallCut ≤ half)
    simp [hi, hl, hh, not_lt_of_ge hh]

/-- The inclusive mass at the second peak pays for the portion of medium
length before the boundary. This does not require a choice from a tied class. -/
theorem medium_crossing_charge (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c) :
    T₀ + m₁ * (1 - z) + smallCut * (c - 1) ≤ tail w x := by
  obtain ⟨hm, hm'⟩ := medium_peak_range L hz hc
  have h₁ := medium_cost_split L hm'
  have h₂ := mul_le_mul_of_nonneg_left (medium_under_lt_overhang L hz hc).le (sub_nonneg.mpr hm.le)
  linarith

omit [Fintype ι] in
theorem medium_length_large {i : ι} (hw : smallCut < w i) (hw' : w i ≤ half)
    (hy : 0 < Y i) : (48 / 1000 : ℚ) < Y i := by
  change 0 < remap (w i) (x i) at hy
  change _ < remap (w i) (x i)
  rw [remap, ite_eq_right (not_lt_of_ge hw'), ite_eq_left hw] at hy ⊢
  exact medium_pos_length hw.le hw' hy

theorem critical_medium_weight (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c)
    (he : c - 1 ≤ 48 / 1000) {i : ι} (hw : smallCut < w i) (hw' : w i ≤ half)
    (hy : 0 < Y i) : m₁ ≤ w i := by
  by_contra! hn
  have hi : Y i ≤ mediumUnder w Y m₁ := by
    unfold mediumUnder
    simpa [hw, hn] using (Finset.single_le_sum
      (f := fun j => if smallCut < w j ∧ w j < m₁ then Y j else 0)
      (fun j _ => by split_ifs <;> simp [len_nonneg L j]) (Finset.mem_univ i))
  linarith [medium_under_lt_overhang L hz hc, medium_length_large hw hw' hy]

theorem overhang_small_tail (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c)
    (ht : tail w x ≤ 84 / 100 - z / 2) : T₀ ≤ 35 / 100 - smallCut * (c - 1) := by
  have h := medium_crossing_charge L hz hc
  have hm := mul_le_mul_of_nonneg_right (medium_peak_range L hz hc).1.le (sub_nonneg.mpr hz)
  have hz₀ : 0 ≤ z := by
    rw [big_cut_eq L]
    exact Finset.sum_nonneg fun i _ => len_nonneg L i
  norm_num [smallCut] at h hm ⊢
  linarith

theorem small_suffix_scaled (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c)
    (ht : tail w x ≤ 84 / 100 - z / 2) (K : Finset ℕ) (hK : ∀ k ∈ K, 2 ≤ k) :
    c < 2 ∧ (2 - c) * (∑ k ∈ K, peak w Y k) ≤ T₀ := by
  have ht₀ : 0 ≤ T₀ := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (L.weight i).1 (remaining_nonneg (len_nonneg L) i)
  have hh := overhang_small_tail L hz hc ht
  have hcut : c < 2 := by
    norm_num [smallCut] at hh ht₀ ⊢
    linarith
  refine ⟨hcut, ?_⟩
  have h := suffix_scaled (fun i => (L.weight i).1) (len_nonneg L) hK (b := smallCut)
    (by norm_num [smallCut]) (by simpa using hcut.le) (by norm_num; linarith)
  simpa using h

theorem large_medium_overhang (L : LocalLP w x) (hz₀ : 0 < z) (hz : z ≤ 1)
    (hb : (9 / 10 : ℚ) < peak w Y 0) (hc : 48 / 1000 ≤ c - 1)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 2 ≤ k) :
    peak w Y 0 + m₁ + (∑ k ∈ K, peak w Y k) ≤ Challenge.ratio := by
  have hc' : 1 < c := by linarith
  obtain ⟨j, hj, he⟩ := exists_big_head L hz₀
  rw [← he] at hb ⊢
  obtain ⟨_, _, _, hbase, hR⟩ := heavy_head_estimates L hj hb
  obtain ⟨hcut, hT⟩ := small_suffix_scaled L hz hc' hR K hK
  let Q := ∑ k ∈ K, peak w Y k
  change (2 - c) * Q ≤ T₀ at hT
  have hQ : Q ≤ 35 / 100 := by
    by_contra! hn
    have hnl := mul_lt_mul_of_pos_left hn (sub_pos.mpr hcut)
    have hx := overhang_small_tail L hz hc' hR
    norm_num [smallCut] at hx hT hnl hc'
    nlinarith only [hx, hT, hnl, hc']
  have hmul := mul_le_mul_of_nonneg_right hQ (show 0 ≤ c - 1 by linarith)
  have hQ' : Q ≤ T₀ + 35 / 100 * (c - 1) := by nlinarith only [hT, hmul]
  have h := medium_crossing_charge L hz hc'
  have hm := mul_le_mul_of_nonneg_right (medium_peak_range L hz hc').2
    (show 0 ≤ z by linarith)
  have hhead := big_head_charge (L.weight j) (active_big_len hj ▸ (mem_bigActive.mp hj).2)
  rw [← active_big_len hj] at hhead
  have hw := (L.weight j).2
  change w j + m₁ + Q ≤ Challenge.ratio
  norm_num [smallCut, half, Challenge.ratio, t, kappa] at hc h hbase hm hhead hQ' ⊢
  linarith only [hc, h, hbase, hm, hhead, hw, hQ']

#print axioms medium_crossing_charge
#print axioms critical_medium_weight
#print axioms large_medium_overhang

end GraphBalancing
