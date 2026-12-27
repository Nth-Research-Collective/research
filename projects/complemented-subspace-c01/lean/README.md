# Lean proof: a negative answer to the complemented subspace problem for `C[0,1]`

This project proves every numbered statement of the paper https://doi.org/10.5281/zenodo.25671392 in Lean 4,
for real and for complex scalars. It uses Mathlib and no other mathematical input.

* `Challenge.lean`: the definitions and the full statements. It imports only Mathlib and has no proofs.
* `Solution.lean`: one theorem for each statement.
* `Verify.lean`: does not compile if a theorem has another type than its statement, or if it uses an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`.
* `COVERAGE.md`: one row for each numbered statement, with each difference from the paper.
* `C01/`: the proofs. `C01/Examples.lean` has an example for each list of hypotheses.

To judge what is proved, read `Challenge.lean` and `COVERAGE.md`. The rest is checked by Lean.

## Versions

Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. `lake-manifest.json` fixes all other packages.

## Run

Install [elan](https://github.com/leanprover/elan). In this folder run:

```bash
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib. The second one compiles this project and prints the axioms of each
theorem. To print them again, run `lake env lean Verify.lean`.
