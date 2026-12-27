# Coverage of the numbered statements

Paper: https://doi.org/10.5281/zenodo.25671392, PDF SHA-256
`251fcb73755033062eaeb2bb3ba0dd802cfc908332b0bb111fb54674dbb3ad52`.

`Challenge.lean` holds the definitions and the statements. `Solution.lean` proves them.
`Verify.lean` checks the types and the axioms. A row is "proved" only if the Lean proof compiles without
`sorry` and uses only `propext`, `Classical.choice`, `Quot.sound`.
`ℝ, ℂ` means one theorem for each field: `..._real` and `..._complex`.

| Paper | Statement (`C01.`) | Theorem (`C01.Solution.`) | State | Difference from the paper |
|---|---|---|---|---|
| Theorem 1 | `Theorem1` | `theorem1` ℝ, ℂ | proved | None. `K` is any compact Hausdorff space in any universe level `u`. |
| Theorem 2 | `Theorem2` | `theorem2` ℝ, ℂ | proved | None. |
| Proposition 3 | `Proposition3` | `proposition3` ℝ, ℂ | proved | None. The matrix fixes the operator `Q`, because each row of `Q h` is the sum of its series. |
| Lemma 4 | `Lemma4` | `lemma4` ℝ, ℂ | proved | None. |
| Lemma 5 | `Lemma5` | `lemma5` | proved | None. The space `E` is real here, as in the paper. |
| Lemma 6 | `Lemma6` | `lemma6` ℝ, ℂ | proved | The finite chain is given by its list of jumps with rates and by `e^{tG}`, not by Poisson clocks. The statement also says that the extension is unique. |
| Lemma 7 | `Lemma7` | `lemma7` ℝ, ℂ | proved | The statement also says that `D_f` is countable (Section 4.1). |
| Proposition 8 | `Proposition8`, `CoordinateNorm` | `proposition8` ℝ, ℂ, `coordinateNorm` | proved | `E` is defined as the closed span of the `F_i` in `C(Ω)`. `CoordinateNorm` proves that over `ℝ` this is the completion of `c₀₀` in the tree norm. |
| Lemma 9 | `Lemma9` | `lemma9` ℝ, ℂ | proved | None. |
| Corollary 10 | `Corollary10` | `corollary10` | proved | `Z` is the range of the projection from the proof of Theorem 1 (`IsConstructedProjection`). The statement covers every isometry `J` in that proof and also says that such a projection exists and has all properties of Theorem 1. The Lean proof is direct and does not use the theorem of de Hevia et al. |
| Proposition 11 | `Proposition11` | `proposition11` ℝ, ℂ | proved | None. |
| Lemma 12 | `Lemma12` | `lemma12` ℝ, ℂ | proved | The statement holds for every embedding of `Ω` whose image contains 0 and 1, and for every bisection order. The paper takes one of them. |

Two conventions apply to all rows.

* Slots have the numbers `0, …, n - 1` instead of `1, …, n`.
* The type of trees also has vertices without leaves below them. The functional, the support and the code do not see
  such a vertex, so it plays the role of the empty tree, as the paper says.

`C01/Examples.lean` proves for each list of hypotheses that an example exists.

## Freeze

`Challenge.lean` was frozen on 2026-12-26 after two readings against the paper.
SHA-256 at the freeze: `3820f0bbee8e0afed4e40412ea027c10736aee5cbd97a1d12a2c9d4014148e79`.
SHA-256 now: `639641cc4f0bf7990c4f4358c8f5e3988eaea11d3c6e4ece188e8ce1c2019276`.

Changes after the freeze:

1. 2026-12-26, `Corollary10`. The first version said that some projection with the properties of Theorem 1 has a range that
   is not isomorphic to a Banach lattice. The paper speaks about its own range `Z`. The new version is about `Z`, through the new
   definition `IsConstructedProjection`, and it implies the first version. Found by the first review.
