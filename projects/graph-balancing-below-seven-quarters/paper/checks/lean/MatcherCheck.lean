import Matcher
import Mathlib.Data.Fintype.Fin

open SlotMatcher

namespace MatcherCheck

def edges (j : Fin 3) : Finset (Fin 3) :=
  if j = 0 then {0, 1} else if j = 1 then {1, 2} else {0}

def slots : List (Fin 3) := [0, 1, 2]

def demo (ss : List (Fin 3)) : Option (Partial (Fin 3) (Fin 3)) :=
  matchJobs edges ss 3 [0, 1, 2] (fun _ => none)

-- To place job 2, move job 1 to slot 2 and move job 0 to slot 1.
theorem two_moves : (demo slots).map (fun p => (p 0, p 1, p 2)) =
    some (some 2, some 0, some 1) := by decide +kernel

theorem no_free_slot : (demo [0, 1]).isNone = true := by decide +kernel

#print axioms two_moves
#print axioms no_free_slot

end MatcherCheck
