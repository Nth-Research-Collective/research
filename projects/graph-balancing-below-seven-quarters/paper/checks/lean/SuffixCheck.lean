import Suffix

open scoped BigOperators
open SlotGeometry

namespace SuffixCheck

def w (i : Fin 3) : ℚ := if i = 2 then 1 / 4 else 3 / 4
def y (_ : Fin 3) : ℚ := 1 / 2
def noLow (i : Fin 3) : ℚ := if i = 2 then 0 else y i

-- Two equal weights end exactly at position one. Slot one takes its
-- peak from the lower class, even though the higher weights are tied.
theorem tie_boundary : cut w y (1 / 2) = 1 ∧ peak w y 1 = 1 / 4 := by decide +kernel

theorem empty_tail : tailCost w noLow (1 / 2) = 0 ∧ peak w noLow 1 = 0 := by decide +kernel

#print axioms tie_boundary
#print axioms empty_tail

end SuffixCheck
