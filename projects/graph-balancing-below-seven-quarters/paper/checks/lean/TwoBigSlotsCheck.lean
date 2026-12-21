import TwoBigSlots

open GraphBalancing SlotGeometry

namespace TwoBigSlotsCheck

def w (i : Fin 4) : ℚ := if i = 0 then 3 / 5 else if i = 1 then 11 / 20 else 2 / 5
def x (i : Fin 4) : ℚ := if i = 0 then 3 / 5 else if i = 1 then 2 / 5 else 1 / 2

theorem feasible_control : LocalLP w x := by
  constructor <;> decide +kernel

theorem two_slots_and_suffix :
    1 < cut w (newLen w x) half ∧
    peak w (newLen w x) 0 = 3 / 5 ∧ peak w (newLen w x) 1 = 11 / 20 ∧
    peak w (newLen w x) 2 = 2 / 5 := by decide +kernel

def atBoundary (i : Fin 4) : ℚ := if i = 0 then 1 else if i = 1 then 0 else x i

theorem exact_boundary :
    cut w (newLen w atBoundary) half = 1 ∧
    peak w (newLen w atBoundary) 1 = 2 / 5 := by decide +kernel

#print axioms feasible_control
#print axioms two_slots_and_suffix
#print axioms exact_boundary

end TwoBigSlotsCheck
