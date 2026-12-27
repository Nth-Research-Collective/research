# Coverage of the paper by the Lean project

Paper: `paper/paper.pdf`, SHA-256 `bf2eea2822fae6ed6dc876e45a57b4b413c5847571b59aa6c2c4f435a03135e0`.
"Proved" means: `lean/Solution.lean` proves the statement of `lean/Challenge.lean`, and `#print axioms` prints only
`propext`, `Classical.choice` and `Quot.sound`. No statement has an extra hypothesis for a quoted theorem.
The last column names a proved example for the hypotheses (files `lean/Examples*.lean`).

| Paper statement | Lean name in `Challenge.lean` | State | Difference from the paper | Example |
|---|---|---|---|---|
| Theorem 1.1 | `Theorem_1_1` | proved | None known. Property A is proved in the probability form and in the pointed finite set form. | `coarselyConvex_real`, `intNet_isNet`, `uniformlyLocallyFinite_intNet` |
| Sentence after Theorem 1.1 (on `X`) | `Theorem_1_1_on_space` | proved | None known. Not a numbered statement. The map is large-scale Lipschitz and has the logarithmic lower bound. | `boundedGeometry_real` |
| Theorem 2.1 | `Theorem_2_1` | proved | None known. | `radialHypotheses_real` |
| Lemma 3.1 | `Lemma_3_1` | proved | None known. | `hyperconvex_real` |
| Corollary 3.2 | `Corollary_3_2` | proved | None known. Clauses: Busemann, CAT(0), coarsely injective, systolic, Helly (also for finite families only), quadric. | `busemannConvex_real`, `isCAT0_real`, `coarselyInjective_real`, `corollary_3_2_graph_examples`, `triangle_example` |
| Sentence before the systolic case: conical geodesic bicombings | `conicalBicombing_conclusion` in `Bicombing.lean` | proved | Not a numbered statement, so it is not in `Challenge.lean`. | `isConicalBicombing_real` |
| Lemma 3.3 | `Lemma_3_3` | proved | None known. | `lemma_3_3_example` |
| Corollary 3.4 | `Corollary_3_4` | proved | None known. One clause for coarsely convex spaces and one clause for each space of Corollary 3.2. | `corollary_3_4_example` |
| Corollary 3.5 | `Corollary_3_5` | proved | Six clauses in the order of the paper. One reading to know: the Lean clause for Artin groups of type FC has a finite set of generators (`[Finite B]`). The paper does not write "finite". This is the convention of the papers [4] and [7] that its proof cites. | `int_isCoarselyConvexGroup`, `int_isSystolicGroup`, `int_isHellyGroup`, `int_isQuadricGroup`, `isWeakGarside_example`, `isTypeFC_freeMatrix`, `isTypeFC_commMatrix` |
| Theorem 4.1 | `Theorem_4_1` | proved | None known. Three clauses. The third clause has the last sentence of the theorem. | `theorem_4_1_example` |
| Lemma 4.2 | `Lemma_4_2` | proved | None known. For the graphical disk complex and for the single-polygon model. | `theorem_4_1_example` |
| Proposition 4.3 | `Proposition_4_3` | proved | Daisies and jasmines are given by the data that determine the diagram and its map (central face, nodes, petals; spokes, petals). | `proposition_4_3_example` |

Basic facts about the definitions are in `lean/Definitions.lean`.

The examples show that the hypotheses can hold. Most of them are simple. The quadric example is a tree, so it has no square. The
example for Theorem 4.1, Lemma 4.2 and Proposition 4.3 is one hexagon without pieces, so the conditions `C(p)` and `T(q)`
hold there for a simple reason. The systolic examples are a line and a full simplex.

No row is open.
