import Challenge
import Solution

example : Challenge.frozen := @Solution.answer

/-- A nondegenerate beam meets all hypotheses together (the sharp example is one). -/
example : ∃ R A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Challenge.IsBeam R A A' := by
  obtain ⟨R, A, A', h, _⟩ := Solution.answer.2
  exact ⟨R, A, A', h⟩

#print axioms Solution.answer
