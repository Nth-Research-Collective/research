import Lengths
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators
open Challenge

namespace GraphBalancing

variable {m n : ℕ}

abbrev Slot (m n : ℕ) := Fin m × Fin n

/-- The total length with weight at least `q` at machine `v`. -/
def prefixMass (g : Instance m n) (x : Fraction n) (v : Fin m) (q : ℚ) : ℚ :=
  ∑ i, if q ≤ g.weight i then length g x v i else 0

/-- The strict comparison excludes the slot that starts at the end of a prefix. -/
def slotOK (g : Instance m n) (x : Fraction n) (i : Fin n) (a : Slot m n) : Prop :=
  0 < length g x a.1 i ∧ (a.2.val : ℚ) < prefixMass g x a.1 (g.weight i)

instance (g : Instance m n) (x : Fraction n) (i : Fin n) (a : Slot m n) :
    Decidable (slotOK g x i a) :=
  inferInstanceAs (Decidable (_ ∧ _))

def allowed (g : Instance m n) (x : Fraction n) (i : Fin n) : Finset (Slot m n) :=
  Finset.univ.filter (slotOK g x i)

@[simp] theorem mem_allowed {g : Instance m n} {x : Fraction n} {i : Fin n} {a : Slot m n} :
    a ∈ allowed g x i ↔ slotOK g x i a := by simp [allowed]

theorem prefix_le_n {g : Instance m n} {T : ℚ} {x : Fraction n} (hf : feasible g T x)
    (v : Fin m) (q : ℚ) : prefixMass g x v q ≤ n := by
  unfold prefixMass
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact (length_range hf v i).2
      · norm_num
    _ = n := by simp

private def neighbors (g : Instance m n) (x : Fraction n) (U : Finset (Fin n)) :=
  U.biUnion (allowed g x)

private def fiber (g : Instance m n) (x : Fraction n) (U : Finset (Fin n)) (v : Fin m) :=
  (neighbors g x U).filter fun a => a.1 = v

/-- The lightest active job in the subset exposes enough slots at `v`
to cover the subset's fractional mass there. -/
private theorem mass_le_fiber_card {g : Instance m n} {T : ℚ} {x : Fraction n}
    (hf : feasible g T x) (U : Finset (Fin n)) (v : Fin m) :
    (∑ i ∈ U, length g x v i) ≤ ((fiber g x U v).card : ℚ) := by
  let A := U.filter (fun i => 0 < length g x v i)
  have hsum : (∑ i ∈ U, length g x v i) = ∑ i ∈ A, length g x v i := by
    simp only [A, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hp
    · rfl
    · exact le_antisymm (le_of_not_gt hp) (length_range hf v i).1
  rw [hsum]
  by_cases hA : A.Nonempty
  · let W := A.image g.weight
    have hW : W.Nonempty := hA.image _
    obtain ⟨j, hj, hweight⟩ := Finset.mem_image.mp (W.min'_mem hW)
    have hmin (i : Fin n) (hi : i ∈ A) : g.weight j ≤ g.weight i :=
      hweight.symm ▸ W.min'_le _ (Finset.mem_image_of_mem _ hi)
    have hj' := Finset.mem_filter.mp hj
    let p := prefixMass g x v (g.weight j)
    have hp : (∑ i ∈ A, length g x v i) ≤ p := by
      unfold p prefixMass
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin i hi⟩
      · exact fun i _ _ => (length_range hf v i).1
    have hceil : ⌈p⌉₊ ≤ n := Nat.ceil_le.mpr (prefix_le_n hf v (g.weight j))
    let f (k : Fin ⌈p⌉₊) : ↑(fiber g x U v) :=
      ⟨(v, Fin.castLE hceil k), Finset.mem_filter.mpr ⟨
        Finset.mem_biUnion.mpr ⟨j, hj'.1, mem_allowed.mpr ⟨hj'.2, Nat.lt_ceil.mp k.isLt⟩⟩,
        rfl⟩⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      exact Fin.ext (congrArg (fun z => z.val.2.val) hab)
    have hc : ⌈p⌉₊ ≤ (fiber g x U v).card := by
      simpa using Fintype.card_le_of_injective f hfinj
    exact hp.trans ((Nat.le_ceil p).trans (by exact_mod_cast hc))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    exact Nat.cast_nonneg _

/-- Hall's condition for every subset of jobs, including the empty subset. -/
theorem hall_slots {g : Instance m n} {T : ℚ} {x : Fraction n} (hf : feasible g T x)
    (U : Finset (Fin n)) : U.card ≤ (U.biUnion (allowed g x)).card := by
  have hcard : (neighbors g x U).card = ∑ v : Fin m, (fiber g x U v).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
  have h : (U.card : ℚ) ≤ ((neighbors g x U).card : ℚ) := calc
    _ = ∑ i ∈ U, ∑ v, length g x v i := by simp [sum_length hf]
    _ = ∑ v, ∑ i ∈ U, length g x v i := Finset.sum_comm
    _ ≤ ∑ v : Fin m, ((fiber g x U v).card : ℚ) :=
      Finset.sum_le_sum (fun v _ => mass_le_fiber_card hf U v)
    _ = _ := by rw [hcard]; norm_cast
  change U.card ≤ (neighbors g x U).card
  exact_mod_cast h

#print axioms hall_slots

end GraphBalancing
