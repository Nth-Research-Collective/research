import SlotPeaks

open scoped BigOperators

namespace SlotGeometry

variable {ι : Type} [DecidableEq ι]

/-- Finite summation by parts. `d` can have either sign. If its sum over
each positive upper weight set is nonnegative, so is its weighted sum. -/
theorem weighted_nonneg_of_tails (I : Finset ι) (w d : ι → ℚ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : ∀ q : ℚ, 0 < q → 0 ≤ ∑ i ∈ I, if q ≤ w i then d i else 0) :
    0 ≤ ∑ i ∈ I, w i * d i := by
  induction I using Finset.strongInductionOn generalizing w
  · rename_i I ih
    by_cases hI : I.Nonempty
    · let W := I.image w
      have hW : W.Nonempty := hI.image _
      obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp (W.min'_mem hW)
      have hmin (i : ι) (hi : i ∈ I) : w j ≤ w i := hjw.symm ▸ W.min'_le _
        (Finset.mem_image_of_mem _ hi)
      have htail (q : ℚ) (hq : 0 < q) :
          0 ≤ ∑ i ∈ I.erase j, if q ≤ w i - w j then d i else 0 := by
        have h' := h (q + w j) (add_pos_of_pos_of_nonneg hq (hw j hj))
        rw [← Finset.sum_erase_add _ _ hj] at h'
        have hnot : ¬ q + w j ≤ w j := by linarith
        simp only [hnot, ite_false, add_zero] at h'
        simpa only [le_sub_iff_add_le] using h'
      have hh := ih (I.erase j) (Finset.erase_ssubset hj) (fun i => w i - w j)
        (fun i hi => sub_nonneg.mpr (hmin i (Finset.mem_of_mem_erase hi))) htail
      have hc : 0 ≤ w j * (∑ i ∈ I, d i) := by
        by_cases hp : 0 < w j
        · have hs := h (w j) hp
          have he : (∑ i ∈ I, if w j ≤ w i then d i else 0) = ∑ i ∈ I, d i :=
            Finset.sum_congr rfl (fun i hi => ite_eq_left (hmin i hi))
          rw [he] at hs
          exact mul_nonneg hp.le hs
        · rw [le_antisymm (le_of_not_gt hp) (hw j hj), zero_mul]
      calc
        0 ≤ (∑ i ∈ I.erase j, (w i - w j) * d i) + w j * (∑ i ∈ I, d i) :=
          add_nonneg hh hc
        _ = ∑ i ∈ I, (w i - w j) * d i + w j * (∑ i ∈ I, d i) := by
          rw [← Finset.sum_erase_add I (fun i => (w i - w j) * d i) hj]
          simp
        _ = ∑ i ∈ I, w i * d i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

#print axioms weighted_nonneg_of_tails

variable {κ : Type} [DecidableEq κ]

theorem weighted_le_of_tails (I : Finset ι) (K : Finset κ) (w y : ι → ℚ) (v z : κ → ℚ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i ∈ K, 0 ≤ v i)
    (ht : ∀ q : ℚ, 0 < q →
      (∑ k ∈ K, if q ≤ v k then z k else 0) ≤ ∑ i ∈ I, if q ≤ w i then y i else 0) :
    (∑ k ∈ K, v k * z k) ≤ ∑ i ∈ I, w i * y i := by
  have hn (p : ι ⊕ κ) (hp : p ∈ I.disjSum K) : 0 ≤ Sum.elim w v p := by
    cases p with
    | inl i => exact hw i (by simpa using hp)
    | inr k => exact hv k (by simpa using hp)
  have hh (q : ℚ) (hq : 0 < q) :
      0 ≤ ∑ p ∈ I.disjSum K, if q ≤ Sum.elim w v p then Sum.elim y (fun k => -z k) p else 0 := by
    rw [Finset.sum_disjSum]
    change 0 ≤ (∑ i ∈ I, if q ≤ w i then y i else 0) + ∑ k ∈ K, if q ≤ v k then -z k else 0
    have hr : (∑ k ∈ K, if q ≤ v k then -z k else 0) =
        -(∑ k ∈ K, if q ≤ v k then z k else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    rw [hr, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (ht q hq)
  have h := weighted_nonneg_of_tails (I.disjSum K) (Sum.elim w v) (Sum.elim y (fun k => -z k)) hn hh
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at h
  exact sub_nonneg.mp h

end SlotGeometry
