import SlotHall

open Challenge GraphBalancing

namespace SlotCheck

def star : Instance 3 2 where
  weight j := if j = 0 then 1 else 1 / 2
  endpoint j side := if side then (if j = 0 then 1 else 2) else 0

def split (d : ℚ) : Fraction 2 := fun j => if j = 0 then 1 / 2 + d else 1 / 2 - d

theorem boundary_feasible : feasible star 1 (split 0) := by
  unfold feasible incident fractionAt
  decide +kernel

theorem overhang_feasible : feasible star 1 (split (2 * s)) := by
  unfold feasible incident fractionAt
  decide +kernel

theorem boundary_k1 : ¬ slotOK star (split 0) 1 (0, 1) := by decide +kernel

theorem overhang_k1 : slotOK star (split (2 * s)) 1 (0, 1) := by decide +kernel

theorem exact_overhang :
    prefixMass star (split (2 * s)) 0 (1 / 2) = 1 + 747 / 10000000000 := by
  decide +kernel

#print axioms boundary_k1
#print axioms overhang_k1
#print axioms exact_overhang

end SlotCheck
