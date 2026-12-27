import Challenge
import Solution
import C01.Examples

/-!
# Check of the types and of the axioms

This file does not compile if a proof in `Solution.lean` has another type than the statement in
`Challenge.lean`, or if it uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

/-- `check_result foo : T` checks that `foo` has type `T`, prints its axioms, and fails on any axiom that is not standard. -/
elab "check_result " n:ident " : " t:term : command => do
  elabCommand (← `(example : $t := @$n))
  let c ← liftCoreM (realizeGlobalConstNoOverloadWithInfo n)
  let ax ← collectAxioms c
  let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  unless bad.isEmpty do throwError "{c} uses the axioms {bad.toList}"
  logInfo m!"{c} : {t}\naxioms: {ax.toList}"

universe u

check_result C01.Solution.theorem1_real : C01.Theorem1.{u} ℝ
check_result C01.Solution.theorem1_complex : C01.Theorem1.{u} ℂ
check_result C01.Solution.theorem2_real : C01.Theorem2 ℝ
check_result C01.Solution.theorem2_complex : C01.Theorem2 ℂ
check_result C01.Solution.proposition3_real : C01.Proposition3.{u} ℝ
check_result C01.Solution.proposition3_complex : C01.Proposition3.{u} ℂ
check_result C01.Solution.lemma4_real : C01.Lemma4.{u} ℝ
check_result C01.Solution.lemma4_complex : C01.Lemma4.{u} ℂ
check_result C01.Solution.lemma5 : C01.Lemma5
check_result C01.Solution.lemma6_real : C01.Lemma6 ℝ
check_result C01.Solution.lemma6_complex : C01.Lemma6 ℂ
check_result C01.Solution.lemma7_real : C01.Lemma7 ℝ
check_result C01.Solution.lemma7_complex : C01.Lemma7 ℂ
check_result C01.Solution.coordinateNorm : C01.CoordinateNorm
check_result C01.Solution.proposition8_real : C01.Proposition8 ℝ
check_result C01.Solution.proposition8_complex : C01.Proposition8 ℂ
check_result C01.Solution.lemma9_real : C01.Lemma9.{u} ℝ
check_result C01.Solution.lemma9_complex : C01.Lemma9.{u} ℂ
check_result C01.Solution.corollary10 : C01.Corollary10.{u}
check_result C01.Solution.proposition11_real : C01.Proposition11 ℝ
check_result C01.Solution.proposition11_complex : C01.Proposition11 ℂ
check_result C01.Solution.lemma12_real : C01.Lemma12 ℝ
check_result C01.Solution.lemma12_complex : C01.Lemma12 ℂ

/-! The examples for the lists of hypotheses. -/

#print axioms C01.example_proposition3
#print axioms C01.example_lemma4
#print axioms C01.example_lemma5
#print axioms C01.example_treeSemigroup
#print axioms C01.example_lemma12
