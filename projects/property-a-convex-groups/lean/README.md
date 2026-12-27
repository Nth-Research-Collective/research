# Property A for coarsely convex spaces: Lean proof

This Lean 4 project proves every numbered statement of the paper "Property A for coarsely convex spaces of bounded
geometry and exactness of coarsely convex groups", https://doi.org/10.5281/zenodo.25672527.

In Corollary 3.5 an Artin group of type FC has a finite set of generators, as in the papers that the paper cites for this case.

Lean checks the proofs. A person must still compare the statements in `Challenge.lean` with the statements of the paper.
`COVERAGE.md` lists each difference.

## Paper statement and Lean declaration

The statements are in `Challenge.lean`. The proofs are in `Solution.lean`.

| Paper | Statement in `Challenge.lean` | Proof in `Solution.lean` |
|---|---|---|
| Theorem 1.1 | `Theorem_1_1` | `Theorem_1_1` |
| Sentence after Theorem 1.1 (not numbered) | `Theorem_1_1_on_space` | `Theorem_1_1_on_space` |
| Theorem 2.1 | `Theorem_2_1` | `Theorem_2_1` |
| Lemma 3.1 | `Lemma_3_1` | `Lemma_3_1` |
| Corollary 3.2 | `Corollary_3_2` | `Corollary_3_2` |
| Lemma 3.3 | `Lemma_3_3` | `Lemma_3_3` |
| Corollary 3.4 | `Corollary_3_4` | `Corollary_3_4` |
| Corollary 3.5 | `Corollary_3_5` | `Corollary_3_5` |
| Theorem 4.1 | `Theorem_4_1` | `Theorem_4_1` |
| Lemma 4.2 | `Lemma_4_2` | `Lemma_4_2` |
| Proposition 4.3 | `Proposition_4_3` | `Proposition_4_3` |

One reading to know: in Corollary 3.5 the clause for Artin groups of type FC has a finite set of generators
(`[Finite B]` in Lean). The paper does not write "finite" there. The papers that it cites for this case use that convention.

## Files

- `Challenge.lean`: the definitions and the full statements. It imports only Mathlib. Read this file first.
- `Solution.lean`: a proof of each statement.
- `Verify.lean`: checks that the proofs have the types of `Challenge.lean`, and prints the axioms.
- `Examples.lean` and `Examples*.lean`: examples for the hypotheses of each statement.
- `Definitions.lean`: basic facts about the definitions.
- `Bicombing.lean`: the remark of the paper about conical geodesic bicombings.
- `COVERAGE.md`: one row for each statement of the paper.
- All other files: the proofs.

## Versions

Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. `lake-manifest.json` fixes all other packages.

## Run

You need [elan](https://github.com/leanprover/elan). The exact versions of Lean and Mathlib are in `lean-toolchain` and
`lake-manifest.json`.

```
lake exe cache get
lake build
lake env lean Verify.lean
```

The last command must print, for each statement, only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Prior work

The step from Property A of a group to exactness of the reduced group C*-algebra has an earlier Lean proof in the public
repository `SauersML/group-approximation` (2026-09-18). The proof here is independent of it. We found no earlier formal
proof of Property A for coarsely convex spaces.
