import MediumOverhang

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

def classActive (w x : ι → ℚ) : Finset ι :=
  Finset.univ.filter fun i => smallCut < w i ∧ 0 < newLen w x i

local notation "Y" => newLen w x
local notation "z" => cut w Y half
local notation "c" => cut w Y smallCut
local notation "T₀" => tailCost w Y smallCut
local notation "J" => classActive w x

theorem mem_classActive {i : ι} : i ∈ J ↔ smallCut < w i ∧ 0 < Y i := by simp [classActive]

theorem big_subset_class : bigActive w x ⊆ J := by
  intro i hi
  obtain ⟨hw, hy⟩ := mem_bigActive.mp hi
  exact mem_classActive.mpr ⟨(by norm_num [smallCut, half] : smallCut < half).trans hw, hy⟩

theorem class_cut_eq (L : LocalLP w x) : c = ∑ i ∈ J, Y i := by
  rw [cut, classActive, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw : smallCut < w i
  · by_cases hp : 0 < Y i
    · simp [hw, hp]
    · have he : Y i = 0 := le_antisymm (le_of_not_gt hp) (len_nonneg L i)
      simp [he]
  · simp [hw]

theorem class_cost_budget (L : LocalLP w x) : (∑ i ∈ J, w i * x i) + T₀ ≤ 1 := by
  refine le_trans ?_ L.cost
  rw [classActive, Finset.sum_filter, tailCost, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hw : smallCut < w i
  · by_cases hy : 0 < Y i
    · simp [hw, hy, remaining, not_le.mpr hw]
    · simp [hw, hy, remaining, not_le.mpr hw, mul_nonneg (L.weight i).1 (L.frac i).1]
  · have hhalf : ¬ half < w i := not_lt_of_ge ((le_of_not_gt hw).trans (by norm_num [smallCut, half]))
    have he : Y i = x i := by simp [newLen, remap, hw, hhalf]
    simp [hw, remaining, le_of_not_gt hw, he]

omit [Fintype ι] in
theorem medium_len_eq {i : ι} (hw : smallCut < w i) (hle : w i ≤ half) : Y i = medium (w i) (x i) := by
  simp [newLen, remap, hw, not_lt_of_ge hle]

private theorem small_charge_of_active [DecidableEq ι] (L : LocalLP w x) {j i : ι} (hb : (9 / 10 : ℚ) < w j)
    (ha : lo < x j) (hi : i ∈ J) :
    smallCut * Y i ≤ w i * x i +
      (if i ∈ mediumAtLeast w x (half - s) then smallCut * s else 0) := by
  obtain ⟨hw, hy⟩ := mem_classActive.mp hi
  have hs : 0 ≤ smallCut * s := by norm_num [smallCut, s]
  by_cases hbig : half < w i
  · have he := active_big_len (mem_bigActive.mpr ⟨hbig, hy⟩)
    have h := big_small_charge hbig.le (L.frac i).1 (he ▸ hy)
    rw [← he] at h
    exact h.trans (le_add_of_nonneg_right (by split_ifs <;> simp [hs]))
  · have hhalf := le_of_not_gt hbig
    have hα := medium_frac_of_heavy L (show 3 / 4 < w j by linarith) hw hhalf
    have ht : x i < 19 / 20 := by norm_num [lo, t] at ha; linarith
    have he := medium_len_eq (x := x) hw hhalf
    have h := medium_small_charge hw.le (L.frac i).1 ht
    rw [← he] at h
    refine h.trans (add_le_add_right ?_ _)
    by_cases hcentral : |x i - half| ≤ s
    · have hc : half - s ≤ x i := by linarith [(abs_le.mp hcentral).1]
      have ht : i ∈ mediumAtLeast w x (half - s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hhalf, hc⟩
      simp [hcentral, ht]
    · rw [ite_eq_right hcentral]
      split_ifs <;> simp [hs]

theorem small_charge_sum (L : LocalLP w x) {j : ι} (hj : j ∈ J) (hb : (9 / 10 : ℚ) < w j)
    (ha : lo < x j) : w j * x j + smallCut * (c - Y j) + T₀ ≤ 1 + 2 * s := by
  classical
  let S := (J).erase j
  let D := mediumAtLeast w x (half - s)
  have hpoint := Finset.sum_le_sum (s := S) fun i hi =>
    small_charge_of_active L hb ha (Finset.mem_of_mem_erase hi)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hpoint
  have hErr : (∑ i ∈ S, if i ∈ D then smallCut * s else 0) ≤ 2 * s := by
    rw [← Finset.sum_filter]
    have hsub : S.filter (· ∈ D) ⊆ D := fun i hi => (Finset.mem_filter.mp hi).2
    have hcard : ((S.filter (· ∈ D)).card : ℚ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (medium_up_card L)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ smallCut * s by norm_num [smallCut, s])
    norm_num [smallCut, s] at hm ⊢
    linarith
  have hL := class_cost_budget L
  have hc := class_cut_eq L
  rw [← Finset.sum_erase_add _ (fun i => w i * x i) hj] at hL
  rw [← Finset.sum_erase_add _ Y hj] at hc
  have he : c - Y j = ∑ i ∈ S, Y i := by linarith
  rw [he]
  linarith

theorem heavy_no_medium_overhang (L : LocalLP w x) (hz₀ : 0 < z)
    (hb : (9 / 10 : ℚ) < peak w Y 0) (hc : c ≤ 1)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    peak w Y 0 + (∑ k ∈ K, peak w Y k) ≤ Challenge.ratio := by
  obtain ⟨j, hj, hjw⟩ := exists_big_head L hz₀
  rw [← hjw] at hb ⊢
  obtain ⟨he, ha, hy, _, _⟩ := heavy_head_estimates L hj hb
  have hh := small_charge_sum L (big_subset_class hj) hb ha
  have hc₀ : 0 ≤ c := by rw [class_cut_eq L]; exact Finset.sum_nonneg fun i _ => len_nonneg L i
  have hk := suffix_additive (fun i => (L.weight i).1) (len_nonneg L) hK (b := smallCut)
    (by norm_num [smallCut]) (by simpa using hc) (by simpa using sub_le_self (1 : ℚ) hc₀)
  simp only [Nat.cast_one, sub_sub_cancel] at hk
  by_cases hhig : x j < hi
  · have hsp := h_head_below_top (L.weight j).2 (L.frac j).2 hhig
      (he ▸ (mem_bigActive.mp hj).2)
    rw [← he] at hsp
    norm_num [smallCut, Challenge.ratio, t, s] at hh hk hy hsp ⊢
    linarith only [hh, hk, hy, hsp]
  · have htop := he.trans (h_top (le_of_not_gt hhig))
    have hsp := h_head_charge (L.weight j) (he ▸ (mem_bigActive.mp hj).2)
    rw [← he] at hsp
    have heq : Y j = 1 := htop
    norm_num [smallCut, Challenge.ratio, t, s] at hh hk hsp ⊢
    linarith only [hh, hk, hsp, heq, (L.weight j).2]

#print axioms class_cost_budget
#print axioms heavy_no_medium_overhang

end GraphBalancing
