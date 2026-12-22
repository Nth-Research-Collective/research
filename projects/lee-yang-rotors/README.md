# Partition function zeros of ferromagnetic classical rotors with any number of components are purely imaginary

Ian D'Ambrosio, Nth Research Collective.

The theorem: for isotropic `D`-component rotors on any finite graph with ferromagnetic couplings, for every `D >= 2`,
all zeros of the partition function in the magnetic field are purely imaginary.

Publication and permanent archive: [doi:10.5281/zenodo.25511644](https://doi.org/10.5281/zenodo.25511644)

| Path | Content |
|---|---|
| `paper/` | The paper (TeX and PDF) |
| `lean/LeeYang/Challenge.lean` | Definitions and statements of all theorems and corollaries. Imports only Mathlib. No proofs. |
| `lean/LeeYang/Solution.lean` | Proofs of the frozen statements |
| `lean/LeeYang/Check.lean` | Final check: `example : Challenge.frozen := @Solution.answer`, axioms, examples that satisfy the hypotheses |
| `lean/LeeYang/*.lean` | Supporting modules |
| `code/verify_lee_yang.py` | Independent exact checks in rational arithmetic (Python standard library only) |

## Replay

```sh
cd lean
lake exe cache get
lake build
```

`lake build` prints the axioms of `Solution.answer`. They must be exactly `propext`, `Classical.choice` and `Quot.sound`.
Lean and Mathlib are both v4.32.2, fixed by `lean-toolchain` and `lake-manifest.json`.

```sh
python3 code/verify_lee_yang.py
```

All 17 parts must pass. This takes about 15 seconds.

## What is verified

Every theorem and corollary of the paper (Theorems 1.1 to 1.3, 3.1, 4.1, 5.1 and Corollaries 1.4, 1.5, 5.2).
Table 1 of the paper lists the Lean declaration for each statement and for the supporting lemmas.
The remarks in Section 7 and the historical statements are not formalized.
