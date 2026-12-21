import CriticalSums

open GraphBalancing SlotGeometry

namespace HeavySmallCutCheck

def w (i : Fin 2) : ℚ := if i = 0 then 19 / 20 else 1 / 20
def x (_ : Fin 2) : ℚ := 1

theorem feasible_boundary : LocalLP w x := by
  constructor <;> decide +kernel

-- The head ends exactly at slot one. The small job occupies the next slot.
theorem exact_small_cut :
    let y := newLen w x
    cut w y half = 1 ∧ cut w y smallCut = 1 ∧
      peak w y 0 = 19 / 20 ∧ peak w y 1 = 1 / 20 := by decide +kernel

#print axioms feasible_boundary
#print axioms exact_small_cut

end HeavySmallCutCheck
