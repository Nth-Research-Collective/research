import Challenge

namespace ModelCheck

open Challenge

def zeros : List (Expr 12) := List.replicate 12 (.inl 0)

/-- The first false bit merges two terms and changes state. The second adds 1.
A true bit resets all registers and returns to state zero. -/
def sample : Code 12 :=
  [((1, .inr [(0, 1), (1, -1)] :: List.replicate 11 (.inl 0)),
    (0, zeros), .inr [(1, 0)]),
   ((1, .inr [(0, 1)] :: List.replicate 11 (.inl 0)),
    (0, zeros), .inr [(0, 0)])]

theorem sample_admissible : Admissible sample := by
  unfold Admissible
  decide

theorem sample_costs :
    cost sample [] = 0 ∧ cost sample [false] = (-1 : ℤ) ∧
      cost sample [false, false] = 0 ∧ cost sample [false, true] = 0 := by
  decide

def duplicate : Code 12 :=
  [((0, .inr [(0, 0)] :: .inr [(0, 1)] :: List.replicate 10 (.inl 0)),
    (0, zeros), .inr [(0, 0)])]

theorem duplicate_rejected : ¬Admissible duplicate := by
  unfold Admissible
  decide

end ModelCheck

#check Challenge.frozen
#print axioms Challenge.frozen
#print axioms ModelCheck.sample_admissible
#print axioms ModelCheck.sample_costs
#print axioms ModelCheck.duplicate_rejected
