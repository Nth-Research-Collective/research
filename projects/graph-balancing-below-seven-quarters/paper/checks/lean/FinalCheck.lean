import Challenge
import Solution
import ScopeCheck

example : Challenge.frozen := @Solution.answer

namespace FinalCheck

open Challenge GraphBalancing

theorem rounded_example :
    let σ := round ScopeCheck.graph (4 / 5) ScopeCheck.split
    load ScopeCheck.graph σ 0 ≤ ratio * (4 / 5) ∧
      load ScopeCheck.graph σ 1 ≤ ratio * (4 / 5) := by decide +kernel

#print axioms rounded_example

end FinalCheck
