import Challenge
import Solution

universe u

example : Challenge.frozen.{u} := @Solution.answer.{u}

#print axioms Solution.answer
