import Solution
import ExamplesSpace
import ExamplesLine
import ExamplesHexagon
import ExamplesGroup
import ExamplesMore

/-!
# Examples for the hypotheses of each statement

* Theorem 1.1: `boundedGeometry_real`, `coarselyConvex_real` (the real line with the net of integers).
* Theorem 2.1: `radialHypotheses_real`. Lemma 3.1: `hyperconvex_real`. Lemma 3.3: `lemma_3_3_example`.
* Corollary 3.2: `busemannConvex_real`, `isCAT0_real`, `coarselyInjective_real`, and
  `corollary_3_2_graph_examples` (the line graph on the integers).
* Corollary 3.4: `corollary_3_4_example` (the integers act on the real line).
* Corollary 3.5: `int_isCoarselyConvexGroup`, `int_isSystolicGroup`, `int_isHellyGroup`,
  `int_isQuadricGroup`, `isWeakGarside_example`, `isTypeFC_freeMatrix`.
* More: `triangle_example` (a systolic complex with a triangle), `isTypeFC_commMatrix` (an Artin group with a
  relator).
* Theorem 4.1 and Lemma 4.2: `theorem_4_1_example`. Proposition 4.3: `proposition_4_3_example`.

Below, some statements are applied to these examples.
-/

namespace PropA.Examples

/-- The net of integers in the real line has all conclusions of Theorem 1.1. -/
theorem intNet_conclusion : MainConclusion intNet :=
  Solution.Theorem_1_1 ℝ coarselyConvex_real 1 intNet intNet_isNet uniformlyLocallyFinite_intNet

/-- The infinite cyclic group is exact. -/
theorem int_exact : ExactGroup.{0, 0} Zm := Solution.Corollary_3_5.1 Zm int_isCoarselyConvexGroup

/-- The free group with two generators, as an Artin group without relators, is exact. -/
theorem free_exact : ExactGroup.{0, 0} (ArtinGroup freeMatrix) :=
  Solution.Corollary_3_5.{0, 0, 0}.2.2.2.2.2 (Fin 2) freeMatrix isTypeFC_freeMatrix

/-- The hexagon satisfies the conclusion of Theorem 4.1. -/
theorem hexagon_conclusion : CancellationConclusion hexagon hexagon_connected :=
  (Solution.Theorem_4_1 _ hexagon hexagon_connected hexFamily theorem_4_1_example.1).1
    theorem_4_1_example.2.1 theorem_4_1_example.2.2.1

#print axioms intNet_conclusion
#print axioms int_exact
#print axioms free_exact
#print axioms hexagon_conclusion
#print axioms corollary_3_2_graph_examples
#print axioms corollary_3_4_example
#print axioms int_isSystolicGroup
#print axioms int_isHellyGroup
#print axioms int_isQuadricGroup
#print axioms isWeakGarside_example
#print axioms lemma_3_3_example
#print axioms proposition_4_3_example

end PropA.Examples
