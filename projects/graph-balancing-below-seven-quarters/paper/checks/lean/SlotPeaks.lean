import Rounding

open scoped BigOperators

namespace SlotGeometry

variable {ι : Type} [Fintype ι]

/-- Total length of the incidences at or above a weight threshold. -/
def mass (w y : ι → ℚ) (q : ℚ) : ℚ :=
  ∑ i, if q ≤ w i then y i else 0

def candidates (w y : ι → ℚ) (k : ℕ) : Finset ℚ :=
  insert 0 (((Finset.univ.filter fun i => 0 < y i ∧ (k : ℚ) < mass w y (w i))).image w)

/-- The largest eligible weight in slot `k`, or zero if it has no candidate. -/
def peak (w y : ι → ℚ) (k : ℕ) : ℚ :=
  (candidates w y k).max' ⟨0, Finset.mem_insert_self _ _⟩

theorem peak_nonneg (w y : ι → ℚ) (k : ℕ) : 0 ≤ peak w y k :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_peak {w y : ι → ℚ} {k : ℕ} {i : ι}
    (hy : 0 < y i) (hk : (k : ℚ) < mass w y (w i)) : w i ≤ peak w y k :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hk⟩)))

theorem peak_le {w y : ι → ℚ} {k : ℕ} {q : ℚ} (hq : 0 ≤ q)
    (h : ∀ i, 0 < y i → (k : ℚ) < mass w y (w i) → w i ≤ q) : peak w y k ≤ q := by
  apply Finset.max'_le
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hq
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact h i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2

theorem peak_witness {w y : ι → ℚ} {k : ℕ} (h : 0 < peak w y k) :
    ∃ i, 0 < y i ∧ (k : ℚ) < mass w y (w i) ∧ w i = peak w y k := by
  have hm : peak w y k ∈ candidates w y k := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with hz | hm
  · exact False.elim (h.ne' hz)
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
    exact ⟨i, (Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2, he⟩

theorem mass_antitone {w y : ι → ℚ} (hy : ∀ i, 0 ≤ y i) : Antitone (mass w y) := by
  intro a b hab
  unfold mass
  apply Finset.sum_le_sum
  intro i _
  by_cases hb : b ≤ w i
  · simp [hb, hab.trans hb]
  · by_cases ha : a ≤ w i <;> simp [ha, hb, hy i]

theorem peak_antitone (w y : ι → ℚ) : Antitone (peak w y) := by
  intro k l hkl
  apply peak_le (peak_nonneg _ _ _)
  intro i hi hk
  exact le_peak hi ((by exact_mod_cast hkl : (k : ℚ) ≤ l).trans_lt hk)

private theorem threshold_min {w y : ι → ℚ} (hy : ∀ i, 0 ≤ y i) {q : ℚ}
    (hp : 0 < mass w y q) : ∃ i, 0 < y i ∧ q ≤ w i ∧ mass w y q = mass w y (w i) := by
  let A := Finset.univ.filter fun i => 0 < y i ∧ q ≤ w i
  have hA : A.Nonempty := by
    by_contra hn
    have hz : mass w y q = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hq <;> try rfl
      have hny : ¬ 0 < y i := fun hi => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hq⟩⟩
      exact le_antisymm (le_of_not_gt hny) (hy i)
    exact hp.ne' hz
  let W := A.image w
  have hW : W.Nonempty := hA.image _
  obtain ⟨j, hj, hwj⟩ := Finset.mem_image.mp (W.min'_mem hW)
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨j, hj'.1, hj'.2, Finset.sum_congr rfl ?_⟩
  intro i _
  by_cases hi : q ≤ w i
  · by_cases hiy : 0 < y i
    · have hmin : w j ≤ w i := hwj.symm ▸ W.min'_le _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy, hi⟩))
      simp [hi, hmin]
    · have he := le_antisymm (le_of_not_gt hiy) (hy i)
      simp [hi, he]
  · have hni : ¬ w j ≤ w i := fun hh => hi (hj'.2.trans hh)
    simp [hi, hni]

/-- The strict slot rule gives this exact description of the peak at every
positive threshold, including when two job weights coincide. -/
theorem threshold_iff {w y : ι → ℚ} (hy : ∀ i, 0 ≤ y i) {k : ℕ} {q : ℚ}
    (hq : 0 < q) : q ≤ peak w y k ↔ (k : ℚ) < mass w y q := by
  constructor
  · intro h
    have hm : peak w y k ∈ candidates w y k := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with hz | hm
    · exact False.elim (hq.not_ge (hz ▸ h))
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
      have hqi : q ≤ w i := he ▸ h
      exact (Finset.mem_filter.mp hi).2.2.trans_le (mass_antitone hy hqi)
  · intro h
    obtain ⟨i, hi, hqi, he⟩ := threshold_min hy ((Nat.cast_nonneg k).trans_lt h)
    exact hqi.trans (le_peak hi (he ▸ h))

end SlotGeometry

namespace GraphBalancing

open Challenge

variable {m n : ℕ}

def slotPeak (g : Instance m n) (x : Fraction n) (v : Fin m) (k : ℕ) : ℚ :=
  SlotGeometry.peak g.weight (fun i => length g x v i) k

theorem load_le_sum_peaks {g : Instance m n} {x : Fraction n}
    {p : SlotMatcher.Partial (Fin n) (Slot m n)}
    (hp : SlotMatcher.Valid (allowed g x) Finset.univ p) (v : Fin m) :
    load g (scheduleFrom g p) v ≤ ∑ k : Fin n, slotPeak g x v k.val := by
  have htotal (i : Fin n) : ∃ a, p a = some i := (hp.jobs i).mp (Finset.mem_univ _)
  choose a ha using htotal
  have hinj : Function.Injective a := by
    intro i j he
    exact Option.some.inj ((ha i).symm.trans (he ▸ ha j))
  let U := Finset.univ.filter fun i => g.endpoint i (scheduleFrom g p i) = v
  have hv (i : Fin n) (hi : i ∈ U) : (a i).1 = v :=
    (endpoint_scheduleFrom hp (ha i)).symm.trans (Finset.mem_filter.mp hi).2
  rw [load, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (fun i => (a i).2)
  · intro i hi j hj he
    exact hinj (Prod.ext ((hv i hi).trans (hv j hj).symm) he)
  · intro k _
    exact Finset.mem_univ k
  · intro i hi
    have h := mem_allowed.mp (hp.allowed (a i) i (ha i))
    rw [← hv i hi]
    exact SlotGeometry.le_peak h.1 h.2
  · intro k _ _
    exact SlotGeometry.peak_nonneg _ _ _

#print axioms SlotGeometry.threshold_iff
#print axioms load_le_sum_peaks

end GraphBalancing
