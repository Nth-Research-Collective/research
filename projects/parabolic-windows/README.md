# The probability of convex position and the number of lattice polytopes in every dimension

**Independent and concurrent proof. Diego Tamez posted the sampling limit and the lattice count on 20 December 2026.** See [1Tamez1/mathematical-results](https://github.com/1Tamez1/mathematical-results). This paper claims no priority for these results.

## Result

Take n independent uniform points in a convex body K in dimension d. In 1999 Bárány conjectured the leading behavior of the probability that every point is a vertex of the convex hull. He proved the planar case.

The paper proves the limit in every dimension d ≥ 2: n^{2/(d-1)} times the n-th root of the probability tends to c_d A(K)^{(d+1)/(d-1)}/|K|. Here A(K) is the greatest affine surface area of a convex body inside K, and c_d depends only on d.

The same quantity A(K) gives the leading term of the logarithm of the number of lattice polytopes in K, and of their greatest vertex count. These limits hold for every fixed lattice, uniformly over shifts.

## Earlier work

- Tamez posted the sampling limit and the lattice count before this paper. His note LatticeGlobal also covers shifts, general lattices and vertex weights. The vertex count limit follows from his weighted count by a short argument, which the paper gives.
- The planar limits are due to Bárány, Vershik, Sinai, and Bárány and Prodromou. The order of growth in every dimension was also known.

## Limits

- The paper does not evaluate the constants in dimension three or higher.
- No human expert has checked the proofs.
- This paper has no code and no Lean proof. No part is formalized.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. Authorship and responsibility are stated in the paper. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25675335](https://doi.org/10.5281/zenodo.25675335)
- All versions: [doi:10.5281/zenodo.25675334](https://doi.org/10.5281/zenodo.25675334)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
