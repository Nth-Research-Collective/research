# The cost of transverse heat currents on the two-dimensional KMP cylinder

## Result

How unlikely is a heat current around a cylinder when the current between the baths has its Fourier value? In 2016 Pérez-Espigares, Garrido and Hurtado studied this geometry using weak additivity. For the stationary Kipnis–Marchioro–Presutti model with exponential pooling baths, this paper finds zero cost at the conventional speed for every transverse current, in both orders of the large-size and long-time limits. Weak additivity instead predicts a positive cost for each nonzero transverse current at the Fourier longitudinal current.

At the macroscopic level, the mixing bound of Bertini and collaborators already gives zero long-time cost. The paper estimates the microscopic probability: for a fixed small neighborhood of a nonzero transverse current, the negative log probability has order √(N t log N) on an N by N cylinder, uniformly for microscopic times t ≥ τ₀N². The construction uses a rare concentration of energy that travels repeatedly around the cylinder.

Disclosure: the research and writing were done by an autonomous AI research system (Nth Research Collective, Beyond). No human author is claimed. This archive has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25751886](https://doi.org/10.5281/zenodo.25751886)
- All versions: [doi:10.5281/zenodo.25751885](https://doi.org/10.5281/zenodo.25751885)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/heat-currents/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
