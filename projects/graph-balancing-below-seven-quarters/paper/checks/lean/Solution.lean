import Critical

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

local notation "Y" => newLen w x
local notation "z" => cut w Y half
local notation "c" => cut w Y smallCut

private theorem sum_cover_one (K : Finset ℕ) :
    (∑ k ∈ K, peak w Y k) ≤ peak w Y 0 + (∑ k ∈ K.filter (1 ≤ ·), peak w Y k) := by
  let S := K.filter (1 ≤ ·)
  have hsub : K ⊆ insert 0 S := by
    intro k hk
    by_cases h : k = 0
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, by omega⟩)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := peak w Y)
    (fun k _ _ => peak_nonneg _ _ k)
  rwa [Finset.sum_insert (by simp [S])] at h

private theorem sum_cover_two (K : Finset ℕ) :
    (∑ k ∈ K, peak w Y k) ≤ peak w Y 0 + peak w Y 1 + (∑ k ∈ K.filter (2 ≤ ·), peak w Y k) := by
  let S := K.filter (2 ≤ ·)
  have hsub : K ⊆ insert 0 (insert 1 S) := by
    intro k hk
    by_cases h : k = 0 ∨ k = 1
    · rcases h with rfl | rfl <;> simp
    · have h' : 2 ≤ k := by omega
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, h'⟩))
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := peak w Y)
    (fun k _ _ => peak_nonneg _ _ k)
  rw [Finset.sum_insert (by simp [S]), Finset.sum_insert (by simp [S]), ← add_assoc] at h
  exact h

/-- The sum bound holds on any finite set of slots, including an empty set. -/
theorem sum_peaks_le_ratio (L : LocalLP w x) (K : Finset ℕ) :
    (∑ k ∈ K, peak w Y k) ≤ Challenge.ratio := by
  have h₁ (k : ℕ) (hk : k ∈ K.filter (1 ≤ ·)) : 1 ≤ k := (Finset.mem_filter.mp hk).2
  have h₂ (k : ℕ) (hk : k ∈ K.filter (2 ≤ ·)) : 2 ≤ k := (Finset.mem_filter.mp hk).2
  by_cases hw : 1 < z
  · exact (sum_cover_two K).trans (two_big_slots L hw _ h₂)
  have hz₁ := le_of_not_gt hw
  by_cases hz : z = 0
  · exact (sum_cover_one K).trans (zero_big_slots L hz _ h₁)
  have hz₀ : 0 < z := by
    have h : 0 ≤ z := by rw [big_cut_eq L]; exact Finset.sum_nonneg fun i _ => len_nonneg L i
    exact lt_of_le_of_ne h (fun he => hz he.symm)
  by_cases hb : (9 / 10 : ℚ) < peak w Y 0
  · by_cases hc : 1 < c
    · by_cases he : 48 / 1000 ≤ c - 1
      · exact (sum_cover_two K).trans (large_medium_overhang L hz₀ hz₁ hb he _ h₂)
      · exact (sum_cover_two K).trans (critical_medium_overhang L hz₀ hz₁ hb hc (lt_of_not_ge he) _ h₂)
    · exact (sum_cover_one K).trans (heavy_no_medium_overhang L hz₀ hb (le_of_not_gt hc) _ h₁)
  · exact (sum_cover_one K).trans (one_big_slot_light L hz₀ hz₁ (le_of_not_gt hb) _ h₁)

open Challenge in
theorem slot_sum_le_ratio {m n : ℕ} {g : Instance m n} {x : Fraction n}
    (hf : feasible g 1 x) (v : Fin m) : (∑ k : Fin n, slotPeak g x v k.val) ≤ ratio := by
  let K := (Finset.univ : Finset (Fin n)).image Fin.val
  have he : (∑ k ∈ K, slotPeak g x v k) = ∑ k : Fin n, slotPeak g x v k.val := by
    apply Finset.sum_image
    intro i _ j _ h
    exact Fin.ext h
  rw [← he]
  exact sum_peaks_le_ratio (local_of_feasible hf v) K

end GraphBalancing

namespace Solution

open Challenge GraphBalancing

/-- The exact per-machine guarantee for the executable rounder. -/
theorem round_correct : guarantee GraphBalancing.round := by
  intro m n g T x hf v
  change load g (GraphBalancing.round g T x) v ≤ ratio * T
  by_cases hT : 0 < T
  · obtain ⟨p, _, hp, hround⟩ := round_match hf hT
    rw [hround]
    exact unscale_bound hT ((load_le_sum_peaks hp v).trans (slot_sum_le_ratio (feasible_normalize hT hf) v))
  · have he : T = 0 := le_antisymm (le_of_not_gt hT) hf.1
    subst T
    exact zero_bound hf (GraphBalancing.round g 0 x) v

theorem answer : Challenge.frozen := ⟨GraphBalancing.round, round_correct⟩

#print axioms round_correct
#print axioms answer

end Solution
