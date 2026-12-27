# Property A for coarsely convex spaces of bounded geometry and exactness of coarsely convex groups

## Result

Property A is a condition of Yu on a metric space. It asks for probability distributions on the space, one for each point, so that nearby points get nearly identical distributions and each distribution stays near its point. For a group, Property A is the same as exactness.

The paper proves that every coarsely convex metric space of bounded geometry has Property A, and that every coarsely convex group is exact. Coarse convexity is taken in the full quasigeodesic sense of Fukaya and Oguni. On each uniformly locally finite net the paper builds a Lipschitz map into Hilbert space with compression exponent at least 1/2.

The applications include uniformly locally finite systolic complexes without a dimension restriction, and small cancellation complexes with uniform bounds on their coned relators.

The CAT(0) group case was announced by Peteranderl and Stadler (arXiv:2612.22848, 14 December 2026). Two analytic steps in the paper follow their Lemmas 5.3 and 5.4 closely. The geometric step is different.

## Limits

- No human expert has checked the proofs.
- The paper has no code. Its proofs are written out in the paper. A separate Lean proof of the numbered statements is in [lean/](lean/).

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25672527](https://doi.org/10.5281/zenodo.25672527)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Lean proof

All ten numbered statements of the paper, and the sentence after Theorem 1.1, are proved in Lean 4 from Mathlib. Lean checks the proofs. A person must still compare the Lean statements with the paper. See [lean/README.md](lean/README.md) for the files, the table from paper statement to Lean declaration, and how to build. [lean/COVERAGE.md](lean/COVERAGE.md) lists each difference. Some Lean proofs use another argument than the paper for some steps.

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
