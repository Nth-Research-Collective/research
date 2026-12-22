import Challenge
import Solution
import Control

example : Challenge.frozen := @Solution.answer
example : Challenge.LongContacts 1 1 1 2 := @Control.inhabitedLongContacts

#print axioms Solution.indexComparison
#print axioms Solution.integralComparison
#print axioms Solution.answer
#print axioms Control.inhabitedLongContacts
