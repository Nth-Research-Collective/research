import TwoBigSlots

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

local notation "y" => newLen w x
local notation "z" => cut w y half
local notation "B₀" => peak w y 0

theorem exists_big_head (L : LocalLP w x) (hz : 0 < z) :
    ∃ j ∈ bigActive w x, w j = B₀ := by
  have hw : half < B₀ :=
    (cut_iff (len_nonneg L) (b := half) (by norm_num [half])).mpr (by simpa using hz)
  obtain ⟨j, hy, _, he⟩ := peak_witness ((by norm_num [half] : 0 < half).trans hw)
  exact ⟨j, mem_bigActive.mpr ⟨he ▸ hw, hy⟩, he⟩

theorem head_length_le (L : LocalLP w x) {j : ι} (hj : j ∈ bigActive w x) : y j ≤ z := by
  rw [big_cut_eq L]
  exact Finset.single_le_sum (fun i _ => len_nonneg L i) hj

theorem head_tail_cost (L : LocalLP w x) {j : ι} (hj : j ∈ bigActive w x) :
    w j * x j + (z - y j) / 2 ≤ bigCost w x + kappa / 4 + s := by
  classical
  have hsub : (bigActive w x).erase j ⊆ bigActive w x := Finset.erase_subset _ _
  have hh := big_error_sum L hsub
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hh
  rw [big_cut_eq L, bigCost, ← Finset.sum_erase_add _ y hj,
    ← Finset.sum_erase_add _ (fun i => w i * x i) hj]
  linarith

theorem big_class_additive (L : LocalLP w x) (hz : z ≤ 1) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 1 ≤ k) :
    (∑ k ∈ K, peak w y k) ≤ tail w x + z / 2 := by
  have hz₀ : 0 ≤ z := by
    rw [big_cut_eq L]
    exact Finset.sum_nonneg fun i _ => len_nonneg L i
  have h := suffix_additive (fun i => (L.weight i).1) (len_nonneg L) hK
    (b := half) (by norm_num [half]) (by simpa using hz) (by simpa using sub_le_self (1 : ℚ) hz₀)
  simp only [Nat.cast_one] at h
  change (∑ k ∈ K, peak w y k) ≤ tail w x + half * (1 - (1 - z)) at h
  rw [show half * (1 - (1 - z)) = z / 2 by unfold half; ring] at h
  exact h

theorem zero_big_slots (L : LocalLP w x) (hz : z = 0) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 1 ≤ k) : B₀ + (∑ k ∈ K, peak w y k) ≤ Challenge.ratio := by
  have hb := peak_le_of_cut_le (w := w) (len_nonneg L) (k := 0) (b := half) (by norm_num [half]) (by simp [hz])
  have h := big_class_additive L (by rw [hz]; norm_num) K hK
  have ht := tail_general_budget L
  have hp : 0 ≤ bigCost w x := Finset.sum_nonneg fun i _ => mul_nonneg (L.weight i).1 (L.frac i).1
  rw [hz] at h
  norm_num [half] at hb
  norm_num [Challenge.ratio]
  linarith

theorem one_big_slot_light (L : LocalLP w x) (hz₀ : 0 < z) (hz : z ≤ 1)
    (hb : B₀ ≤ 9 / 10) (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    B₀ + (∑ k ∈ K, peak w y k) ≤ Challenge.ratio := by
  obtain ⟨j, hj, he⟩ := exists_big_head L hz₀
  have hyj := (mem_bigActive.mp hj).2
  have hcharge := big_head_charge (L.weight j) (active_big_len hj ▸ hyj)
  rw [← active_big_len hj] at hcharge
  have hP := head_tail_cost L hj
  have hsum := big_class_additive L hz K hK
  rw [← he] at hb ⊢
  by_cases hw : w j ≤ 3 / 4
  · have hR := tail_general_budget L
    norm_num [Challenge.ratio, kappa, s, t] at *
    linarith only [hw, hR, hcharge, hP, hsum]
  · have hw' : (3 / 4 : ℚ) < w j := lt_of_not_ge hw
    have hye := (active_big_len hj).trans (big_eq_h_of_heavy hw'.le (L.frac j))
    have hR := tail_heavy_budget L hw' (h_active (hye ▸ hyj)).1
    norm_num [Challenge.ratio, kappa, s, t] at *
    linarith only [hb, hR, hcharge, hP, hsum]

theorem heavy_head_estimates (L : LocalLP w x) {j : ι} (hj : j ∈ bigActive w x)
    (hw : (9 / 10 : ℚ) < w j) :
    y j = h (x j) ∧ lo < x j ∧ 2 * t < y j ∧
    w j + z / 2 + tail w x ≤ 7 / 4 - (3 / 4 - w j * (1 - x j) - y j / 2) + 2 * kappa ∧
    tail w x ≤ 84 / 100 - z / 2 := by
  have hw' : (3 / 4 : ℚ) < w j := by linarith
  have he := (active_big_len hj).trans (big_eq_h_of_heavy hw'.le (L.frac j))
  have hy := he ▸ (mem_bigActive.mp hj).2
  obtain ⟨ha, hyt⟩ := h_active hy
  have hP := head_tail_cost L hj
  have hR := tail_heavy_budget L hw' ha
  have hcredit := h_heavy_tail_credit hw.le (L.frac j).1 hy
  rw [← he] at hcredit
  refine ⟨he, ha, he ▸ hyt, ?_, ?_⟩ <;> norm_num [kappa, s, t] at * <;> linarith

#print axioms zero_big_slots
#print axioms one_big_slot_light
#print axioms heavy_head_estimates

end GraphBalancing
