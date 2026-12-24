# Partition function zeros of ferromagnetic classical rotors with any number of components are purely imaginary

Ian D'Ambrosio, Nth Research Collective.

The theorem: for isotropic `D`-component rotors on any finite graph with ferromagnetic couplings, for every `D >= 2`,
all zeros of the partition function in the magnetic field are purely imaginary.

Publication and permanent archive: [doi:10.5281/zenodo.25588600](https://doi.org/10.5281/zenodo.25588600)

| Path | Content |
|---|---|
| `paper/` | The paper (TeX and PDF) |
| `lean/LeeYang/Challenge.lean` | Definitions and statements of all theorems, corollaries and lemmas, and of the claims of Section 7 that Table 1 lists. Imports only Mathlib. No proofs. |
| `lean/LeeYang/Solution.lean` | Proofs of these statements |
| `lean/LeeYang/Check.lean` | Final check: the proofs match `Challenge.theoremStatements`, `Challenge.lemmaStatements` and `Challenge.remarkStatements`; axioms; examples that satisfy the hypotheses |
| `lean/LeeYang/*.lean` | Supporting modules |
| `CHANGES.md` | What changed since version 1 |
| `LEAN_COVERAGE.md` | One row per paper statement: Lean name, match, changes |

## Replay

```sh
cd lean
lake exe cache get
lake build
```

`lake build` prints the axioms of `Solution.answer`, `Solution.lemmas` and `Solution.remarks`. They must be exactly `propext`, `Classical.choice` and `Quot.sound`.
Lean and Mathlib are both v4.32.2, fixed by `lean-toolchain` and `lake-manifest.json`.

## What is verified

Every theorem, corollary and lemma of the paper (Theorems 1.1 to 1.3, 3.1, 4.1, 5.1, Corollaries 1.4, 1.5, 5.2, Lemmas 2.1
to 2.5 and 3.2 to 3.5). Table 1 of the paper lists the Lean declaration for each statement. `LEAN_COVERAGE.md` compares each
statement with its Lean form.

In Section 7, Lean covers the identities and zero statements of Remarks 7.1 and 7.2 and the exact example of Remark 7.3. It does
not cover the statement on J < 0 in Remark 7.3, Remark 7.4, the comparisons with the literature, or the historical statements.
