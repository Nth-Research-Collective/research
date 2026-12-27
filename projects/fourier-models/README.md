# Every operator of Fourier type 2 factors through a Hilbert space

## Result

An operator between complex Banach spaces has Fourier type 2 if it satisfies the Plancherel inequality for vector-valued functions, up to a constant. Kwapień proved in 1972 that a Banach space whose identity operator has Fourier type 2 is isomorphic to a Hilbert space. Whether every operator of Fourier type 2 factors through a Hilbert space was recorded as an open question by Hinrichs (Studia Math., 2001) and by Pietsch (History of Banach Spaces and Linear Operators, 2007).

The paper proves that it does. On every infinite locally compact abelian group the Fourier type 2 norm of an operator equals its Hilbert space factorization norm, with constant one. The same number is the limit of the Fourier type 2 norms over all finite abelian groups as the order grows.

The proof rests on a property of finite Fourier matrices. Fix a size d and an error. On every sufficiently large finite abelian group there are d disjoint sets of sites and d disjoint sets of frequencies with the following property. If each coordinate of a vector is copied to its own set, with suitable phases, then one Fourier transform acts as any prescribed d by d unitary matrix, up to that error. The sets do not depend on the matrix.

## Limits

- The paper gives no bound for the size of the group.
- It treats exponent 2 only.
- No human expert has checked the proofs.
- This paper has no code and no Lean proof. No part is formalized.

This work was produced with material assistance from artificial intelligence, including Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25674901](https://doi.org/10.5281/zenodo.25674901)
- All versions: [doi:10.5281/zenodo.25674900](https://doi.org/10.5281/zenodo.25674900)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
