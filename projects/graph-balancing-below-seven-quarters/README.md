# Graph balancing has a polynomial-time (7/4 − 10^-8)-approximation

## Result

Jansen and Rohwedder (2019) asked whether a polynomial-time algorithm can beat the 7/4 approximation ratio for graph balancing. The paper gives a (7/4 − 10^-8)-approximation. Graph balancing assigns each edge of an undirected multigraph to one endpoint to minimize the largest total processing time at a vertex. The algorithm changes the fractions of a feasible linear program using both the job weight and its fraction, then matches jobs to slots defined by the new fractions.

The paper does not improve the nonconstructive integrality gap bound of 1.749 and does not determine the best approximation ratio. Lean checks the executable rounding algorithm and its exact guarantee for every feasible rational LP input. The paper proves that the LP can be solved in polynomial time.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25498874](https://doi.org/10.5281/zenodo.25498874)
- All versions: [doi:10.5281/zenodo.25498873](https://doi.org/10.5281/zenodo.25498873)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the scripts verify

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need Git, Elan, and Python 3.11 or later. From the repository root, run:

```sh
(cd projects/graph-balancing-below-seven-quarters/paper && shasum -a 256 -c SHA256SUMS.txt)
(cd projects/graph-balancing-below-seven-quarters/paper/checks/lean && lake update && lake exe cache get)
sh projects/graph-balancing-below-seven-quarters/paper/checks/replay.sh
```

A passing run ends with the line `PASS: Solution.answer inhabits Challenge.frozen.`

The Lean build uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The verifier checks the frozen statement in `paper/checks/lean/Challenge.lean`, builds every module with that statement first, and requires the axiom list `[propext, Classical.choice, Quot.sound]` for the main theorems. The Lean theorem takes a feasible rational LP point as input. It does not check LP solvability or the polynomial running time. See `paper/checks/README.md`.
