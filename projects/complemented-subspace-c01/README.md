# A negative answer to the complemented subspace problem for C[0,1]

## Result

Dodos, López-Abad and Todorcevic recorded two open questions about the space C[0,1] of continuous functions on the unit interval. The first asks whether every complemented subspace of C[0,1] is isomorphic to a C(K) space. The second is Rosenthal's fixing problem: does every bounded operator on C[0,1] that fixes a copy of a separable space with no copy of c0 also fix a copy of C[0,1]?

Both answers are no. The paper constructs a bounded projection on C[0,1], over the real or the complex field, whose range has separable dual and contains an infinite-dimensional reflexive subspace with an unconditional basis. The range is not isomorphic to C(K) for any compact Hausdorff space K, so the answer stays negative even when K is not restricted to subsets of [0,1]. The same projection fixes the reflexive subspace pointwise but fixes no copy of C[0,1].

The construction uses a Markov process on ordered trees. At every positive time one countable set carries all transition probabilities. The process preserves a reflexive space of functions up to scalar multiplication. A difference of two time translates turns averages of the process into the projection.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25671392](https://doi.org/10.5281/zenodo.25671392)
- All versions: [doi:10.5281/zenodo.25671391](https://doi.org/10.5281/zenodo.25671391)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive. The proof is written out in the paper. No code or machine calculation enters it.

## Lean proof

All twelve numbered statements of the paper are proved in Lean 4 from Mathlib, for real and complex scalars. See [lean/README.md](lean/README.md) for the files and how to build them. [lean/COVERAGE.md](lean/COVERAGE.md) lists each difference between a Lean statement and the paper.

## Check the files

From the repository root, run:

```sh
(cd projects/complemented-subspace-c01/paper && shasum -a 256 -c SHA256SUMS.txt)
```

A passing run prints `OK` for `paper.pdf` and `paper.tex`.
