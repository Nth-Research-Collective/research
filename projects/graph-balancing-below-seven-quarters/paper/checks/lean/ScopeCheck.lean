import Challenge

open Challenge

namespace ScopeCheck

def graph : Instance 2 3 where
  endpoint i side := if i = 2 ∨ side = true then 1 else 0
  weight i := if i = 2 then 1 / 5 else 3 / 5

def split : Fraction 3 := fun i => if i = 2 then 1 else 1 / 2

theorem feasibleSplit : feasible graph (4 / 5) split := by
  unfold feasible fractionAt incident
  decide +kernel

def schedule : Schedule 3 := fun i => i != 0

theorem loads : load graph schedule 0 = 3 / 5 ∧ load graph schedule 1 = 4 / 5 := by
  unfold load
  decide +kernel

-- A pair can violate the LP even when the load and big-job tests both pass.
def badGraph : Instance 2 2 where
  endpoint _ side := if side = true then 1 else 0
  weight i := if i = 0 then 7 / 10 else 9 / 20

def badSplit : Fraction 2 := fun i => if i = 0 then 3 / 4 else 1 / 2

theorem rejectsPair : ¬ feasible badGraph 1 badSplit := by
  unfold feasible fractionAt incident
  decide +kernel

#check (Challenge.frozen : Prop)
#print axioms Challenge.frozen
#print axioms feasibleSplit
#print axioms loads
#print axioms rejectsPair

end ScopeCheck
