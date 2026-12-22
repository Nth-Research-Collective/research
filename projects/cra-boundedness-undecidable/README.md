# Six-register cost register automata: version 2 replay

This archive contains the paper, its TeX source, and the Lean 4 project.
The paper proves Σ⁰₂-completeness for integer upper boundedness and rational zero isolation with six registers.
The rational theorem also covers the equivalent numerator-one comparison.

## Check the archive

Extract the archive. From the extracted root, run `shasum -a 256 -c SHA256SUMS`.

## Replay the Lean proofs

Install Elan. Run these commands from `lean/`:

```sh
lake exe cache get
lake -Kjobs=1 build SixChallenge
lake -Kjobs=1 build SixVerify
```

The first command fetches the cache for the pinned Mathlib revision.
The second compiles the frozen specification without the solution.
The last checks both proofs against that specification.
`SixInteger.answer` proves the integer theorem. `SixRatUpper.answer` proves the rational theorem.
`SixVerify.lean` reports the transitive axioms. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

The pins are Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
The initial version remains available at <https://doi.org/10.5281/zenodo.25499677>.
