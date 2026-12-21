import Remap

open scoped BigOperators
open Challenge

namespace GraphBalancing

variable {m n : ℕ}

/-- The length of an incidence at a machine. Use this after normalization. -/
def length (g : Instance m n) (x : Fraction n) (v : Fin m) (i : Fin n) : ℚ :=
  remap (g.weight i) (fractionAt g x v i)

theorem fractionAt_range {g : Instance m n} {T : ℚ} {x : Fraction n}
    (hf : feasible g T x) (v : Fin m) (i : Fin n) :
    0 ≤ fractionAt g x v i ∧ fractionAt g x v i ≤ 1 := by
  have hx := hf.2.2.1 i
  unfold fractionAt
  split_ifs
  · exact hx
  · constructor <;> linarith [hx.1, hx.2]
  · norm_num

theorem length_range {g : Instance m n} {T : ℚ} {x : Fraction n}
    (hf : feasible g T x) (v : Fin m) (i : Fin n) :
    0 ≤ length g x v i ∧ length g x v i ≤ 1 := remap_range (fractionAt_range hf v i)

theorem incident_of_length_pos {g : Instance m n} {x : Fraction n} {v : Fin m} {i : Fin n}
    (hy : 0 < length g x v i) : incident g v i := by
  by_contra hi
  rw [incident, not_or] at hi
  simp [length, fractionAt, hi.1, hi.2] at hy

theorem sum_length {g : Instance m n} {T : ℚ} {x : Fraction n}
    (hf : feasible g T x) (i : Fin n) : (∑ v, length g x v i) = 1 := by
  by_cases hl : g.endpoint i false = g.endpoint i true
  · have hx := hf.2.2.2.1 i hl
    have he (v : Fin m) : length g x v i = if g.endpoint i false = v then 1 else 0 := by
      by_cases hv : g.endpoint i false = v
      · simp [length, fractionAt, hv, hx]
      · have hv' : g.endpoint i true ≠ v := by simpa only [← hl] using hv
        simp [length, fractionAt, hv, hv']
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · let y := remap (g.weight i) (x i)
    have he (v : Fin m) : length g x v i =
        (if g.endpoint i false = v then y else 0) +
        (if g.endpoint i true = v then 1 - y else 0) := by
      by_cases hv : g.endpoint i false = v
      · have hv' : g.endpoint i true ≠ v := fun h => hl (hv.trans h.symm)
        simp [length, fractionAt, hv, hv', y]
      · by_cases hv' : g.endpoint i true = v <;>
          simp [length, fractionAt, hv, hv', y, remap_compl]
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

#print axioms length_range
#print axioms incident_of_length_pos
#print axioms sum_length

end GraphBalancing
