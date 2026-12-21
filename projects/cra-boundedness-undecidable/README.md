# Upper boundedness of copyless linear min-plus cost register automata is undecidable

## Result

Almagor, Cadilhac, Mazowiecki, and Pérez (2018; extended version 2020) asked whether upper boundedness of cost register automata (CRAs) is decidable. The paper shows that it is not. Lean 4 checks a computable many-one reduction from nonhalting of Mathlib's partial recursive programs to upper boundedness of deterministic copyless linear integer min-plus CRAs with 12 registers, a binary alphabet, additive offsets in {−1, 0, 1}, and zero resets. This refutes the arbitrary-register decidability conjecture of Draghici, Piórkowski, and Ryzhikov (CSL 2025).

Lean also checks that upper boundedness lies in Σ⁰₂. The Σ⁰₂-completeness claims at 13 registers, for rational zero isolation, and for the big-O problem on linearly ambiguous weighted automata are proved on paper and cross-checked by the Python verifier. Zixuan He posted World Research State preprints WRS-P011343-v1 and WRS-P011334-v1 on December 20, 2026 with related Σ⁰₂-completeness results. The paper claims no priority over them.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25499677](https://doi.org/10.5281/zenodo.25499677)
- All versions: [doi:10.5281/zenodo.25499676](https://doi.org/10.5281/zenodo.25499676)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Lean 4 source](lean/) and the [Python verifier](verify_cra.py)

The folder matches the Zenodo archive, except for this README and `metadata.yaml`.

## Run the checks

The Python check needs Python 3.11 or later. The Lean check needs Git and Elan. From the repository root, run:

```sh
(cd projects/cra-boundedness-undecidable && shasum -a 256 -c SHA256SUMS)
sh projects/cra-boundedness-undecidable/replay.sh
```

A passing Python run ends with the line `PASS: 12-register binary CRA, structured randomized acceptance, 13-register exact transfer, Lemma 14 marked DFA, and linear-ambiguity WA checks verified.`

For the Lean check, run from `projects/cra-boundedness-undecidable/lean`:

```sh
lake exe cache get && lake build
lake env lean Verify.lean
lake env lean Sigma2Upper.lean
```

The build uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. `Verify.lean` imports the frozen statement in `lean/Challenge.lean` and the solution, and checks `example : Challenge.frozen := @Solution.answer`. The reported axioms for `Solution.answer`, `Sigma2Upper.boundedU_sigma2`, and `Sigma2Upper.bounded_sigma2` must be exactly `[propext, Classical.choice, Quot.sound]`. The frozen `Challenge.lean` has SHA-256 `50625aab22e892f290f2e5d58101831ed6452a10d52313944c1b2159704bb956`.

The Lean files prove the reduction and the Σ⁰₂ upper bound. The 13-register, rational zero isolation, and big-O completeness arguments are on paper only. See Table 4 of the paper.
