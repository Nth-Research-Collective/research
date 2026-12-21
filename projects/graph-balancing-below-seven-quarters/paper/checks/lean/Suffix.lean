import TailWeights
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace SlotGeometry

variable {ι : Type} [Fintype ι]

def cut (w y : ι → ℚ) (b : ℚ) : ℚ := ∑ i, if b < w i then y i else 0

def remaining (w y : ι → ℚ) (b : ℚ) (i : ι) : ℚ := if w i ≤ b then y i else 0

def tailCost (w y : ι → ℚ) (b : ℚ) : ℚ := ∑ i, w i * remaining w y b i

omit [Fintype ι] in
theorem remaining_nonneg {w y : ι → ℚ} {b : ℚ} (hy : ∀ i, 0 ≤ y i) (i : ι) :
    0 ≤ remaining w y b i := by unfold remaining; split_ifs <;> simp [hy i]

theorem mass_split (w y : ι → ℚ) {b q : ℚ} (hqb : q ≤ b) :
    mass w y q = cut w y b + mass w (remaining w y b) q := by
  unfold mass cut remaining
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b < w i
  · simp [h, hqb.trans h.le, h.not_ge]
  · simp [h, le_of_not_gt h]

theorem mass_le_cut {w y : ι → ℚ} {b q : ℚ} (hy : ∀ i, 0 ≤ y i) (h : b < q) :
    mass w y q ≤ cut w y b := by
  unfold mass cut
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : q ≤ w i
  · simp [hi, h.trans_le hi]
  · rw [ite_eq_right hi]
    split_ifs <;> first | exact hy i | rfl

theorem peak_le_of_cut_le {w y : ι → ℚ} (hy : ∀ i, 0 ≤ y i) {b : ℚ}
    (hb : 0 ≤ b) {k : ℕ} (hk : cut w y b ≤ k) : peak w y k ≤ b := by
  by_contra hn
  have h := lt_of_not_ge hn
  have hp := (threshold_iff hy (hb.trans_lt h)).mp (le_refl (peak w y k))
  exact (not_lt_of_ge ((mass_le_cut hy h).trans hk)) hp

/-- A slot touches the higher weight class exactly when it starts before
the end of that class. -/
theorem cut_iff {w y : ι → ℚ} (hy : ∀ i, 0 ≤ y i) {b : ℚ} (hb : 0 ≤ b) {k : ℕ} :
    b < peak w y k ↔ (k : ℚ) < cut w y b := by
  constructor
  · intro h
    have hp := (threshold_iff hy (hb.trans_lt h)).1 (le_refl (peak w y k))
    exact hp.trans_le (mass_le_cut hy h)
  · intro h
    let I := Finset.univ.filter fun i => b < w i ∧ 0 < y i
    have hI : I.Nonempty := by
      by_contra he
      have hz : cut w y b = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with hi <;> try rfl
        have hny : ¬ 0 < y i := fun hh => he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hh⟩⟩
        exact le_antisymm (le_of_not_gt hny) (hy i)
      exact (not_lt_of_ge (Nat.cast_nonneg k)) (hz ▸ h)
    let W := I.image w
    have hW : W.Nonempty := hI.image _
    obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp (W.min'_mem hW)
    have hj' := (Finset.mem_filter.mp hj).2
    have hmass : cut w y b = mass w y (w j) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : b < w i
      · by_cases hiy : 0 < y i
        · have hm : w j ≤ w i := hjw.symm ▸ W.min'_le _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hiy⟩))
          simp [hi, hm]
        · simp [le_antisymm (le_of_not_gt hiy) (hy i)]
      · have hwi : ¬ w j ≤ w i := fun hh => hi (hj'.1.trans_le hh)
        simp [hi, hwi]
    exact hj'.1.trans_le (le_peak hj'.2 (hmass ▸ h))

private theorem count_bound {w y : ι → ℚ} (hy : ∀ i, 0 ≤ y i)
    {K : Finset ℕ} {r : ℕ} (hK : ∀ k ∈ K, r ≤ k) {b q : ℚ} (hq : 0 < q)
    (hr : cut w y b ≤ r) {C : ℕ} (hC : C = (K.filter fun k => q ≤ peak w y k).card)
    (hp : 0 < C) : q ≤ b ∧ (C : ℚ) < mass w (remaining w y b) q + (1 - ((r : ℚ) - cut w y b)) := by
  let A := K.filter fun k => q ≤ peak w y k
  have hn : A.Nonempty := Finset.card_pos.mp (hC ▸ hp)
  let k := A.max' hn
  have hk := Finset.mem_filter.mp (A.max'_mem hn)
  have hrk := hK k hk.1
  have hmass := (threshold_iff hy hq).mp hk.2
  have hqb : q ≤ b := by
    by_contra hn'
    have hc := (mass_le_cut hy (lt_of_not_ge hn')).trans hr
    exact (not_lt_of_ge (hc.trans (by exact_mod_cast hrk))) hmass
  have hc : C ≤ k + 1 - r := calc
    C = A.card := hC
    _ ≤ (Finset.Icc r k).card := Finset.card_le_card (fun a ha =>
      Finset.mem_Icc.mpr ⟨hK a (Finset.mem_filter.mp ha).1, A.le_max' a ha⟩)
    _ = k + 1 - r := Nat.card_Icc r k
  have hnat : C + r ≤ k + 1 := by omega
  have hrat : (C : ℚ) + r ≤ (k : ℚ) + 1 := by exact_mod_cast hnat
  rw [mass_split w y hqb] at hmass
  exact ⟨hqb, by linarith⟩

private theorem peak_count (w y : ι → ℚ) (K : Finset ℕ) (q z : ℚ) :
    (∑ k ∈ K, if q ≤ peak w y k then z else 0) = ((K.filter fun k => q ≤ peak w y k).card : ℚ) * z := by
  rw [← Finset.sum_filter]
  simp

/-- Compare the suffix peak load with the suffix fractional load.
The extra weight `b` pays at most one partial slot. -/
theorem suffix_general {w y : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    {K : Finset ℕ} {r : ℕ} (hK : ∀ k ∈ K, r ≤ k) {b α δ : ℚ} (hb : 0 ≤ b)
    (hr : cut w y b ≤ r) (hδ : 0 ≤ δ)
    (hpay : ∀ C : ℕ, 0 < C → ∀ M : ℚ, 0 ≤ M →
      (C : ℚ) < M + (1 - ((r : ℚ) - cut w y b)) → (C : ℚ) * α ≤ M + δ) :
    α * (∑ k ∈ K, peak w y k) ≤ tailCost w y b + b * δ := by
  classical
  let W : ι ⊕ Unit → ℚ := Sum.elim w (fun _ => b)
  let Y : ι ⊕ Unit → ℚ := Sum.elim (remaining w y b) (fun _ => δ)
  let I := (Finset.univ : Finset ι).disjSum ({()} : Finset Unit)
  have hW (i : ι ⊕ Unit) (_ : i ∈ I) : 0 ≤ W i := by cases i <;> first | exact hw _ | exact hb
  have hq (q : ℚ) (hq : 0 < q) :
      (∑ k ∈ K, if q ≤ peak w y k then α else 0) ≤ ∑ i ∈ I, if q ≤ W i then Y i else 0 := by
    simp only [I, Finset.sum_disjSum, Finset.sum_singleton]
    change (∑ k ∈ K, if q ≤ peak w y k then α else 0) ≤
      mass w (remaining w y b) q + (if q ≤ b then δ else 0)
    rw [peak_count]
    let C := (K.filter fun k => q ≤ peak w y k).card
    have hm : 0 ≤ mass w (remaining w y b) q := by
      apply Finset.sum_nonneg
      intro i _
      split_ifs <;> simp [remaining_nonneg hy i]
    change (C : ℚ) * α ≤ mass w (remaining w y b) q + (if q ≤ b then δ else 0)
    by_cases hp : 0 < C
    · obtain ⟨hqb, hc⟩ := count_bound hy hK hq hr (C := C) rfl hp
      simpa only [hqb, ite_true] using hpay C hp _ hm hc
    · have hz : C = 0 := by omega
      simp only [hz, Nat.cast_zero, zero_mul]
      exact add_nonneg hm (by split_ifs <;> simp [hδ])
  have h := weighted_le_of_tails I K W Y (peak w y) (fun _ => α) hW
    (fun k _ => peak_nonneg w y k) hq
  simp only [I, W, Y, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_singleton] at h
  rw [Finset.mul_sum]
  simpa only [tailCost, mul_comm α] using h

theorem suffix_scaled {w y : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    {K : Finset ℕ} {r : ℕ} (hK : ∀ k ∈ K, r ≤ k) {b : ℚ} (hb : 0 ≤ b)
    (hr : cut w y b ≤ r) (hu : (r : ℚ) - cut w y b ≤ 1) :
    ((r : ℚ) - cut w y b) * (∑ k ∈ K, peak w y k) ≤ tailCost w y b := by
  let u : ℚ := (r : ℚ) - cut w y b
  have h : u * (∑ k ∈ K, peak w y k) ≤ tailCost w y b + b * 0 := by
    refine suffix_general hw hy hK hb hr (le_refl 0) ?_
    intro C hC M _ hc
    have hn : 0 ≤ (C : ℚ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast hC)
    have he := mul_nonneg hn (sub_nonneg.mpr hu)
    dsimp only [u] at *
    nlinarith
  simpa [u] using h

theorem suffix_additive {w y : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    {K : Finset ℕ} {r : ℕ} (hK : ∀ k ∈ K, r ≤ k) {b : ℚ} (hb : 0 ≤ b)
    (hr : cut w y b ≤ r) (hu : (r : ℚ) - cut w y b ≤ 1) :
    (∑ k ∈ K, peak w y k) ≤ tailCost w y b + b * (1 - ((r : ℚ) - cut w y b)) := by
  have h := suffix_general hw hy hK hb hr (α := 1) (sub_nonneg.mpr hu)
    (fun C _ M _ hc => by simpa using hc.le)
  simpa using h

#print axioms suffix_scaled
#print axioms suffix_additive
#print axioms cut_iff

end SlotGeometry
