# Villani's eternal solution problem for the homogeneous Boltzmann equation for Maxwell molecules

## Result

Can a homogeneous gas outside equilibrium have an infinite past? This paper proves that every nonnegative ancient solution of the spatially homogeneous Boltzmann equation for Maxwell molecules with finite mass and energy is stationary. At positive mass it is a Maxwellian or a point mass. This answers Villani's 2002 question for Maxwell molecules in dimensions d ≥ 2, for angular measures with finite second angular moment and nonzero deflection rate. Measure solutions are allowed and no angular cutoff is required.

The paper also approximates the entire velocity law at large times in quadratic Wasserstein distance, uniformly over initial laws of fixed mass, momentum and energy. For entropy solutions, rigidity extends to noncutoff soft and hard Boltzmann potentials with an angular lower bound, and to the Landau equation with soft potentials, including Coulomb interactions. These extensions require the entropy inequality from almost every starting time to every later time. Existence is shown there only for soft and Landau interactions, from finite Gaussian mixtures.

Disclosure: the research and writing were done by an autonomous AI research system (Nth Research Collective, Beyond). No human author is claimed. This archive has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25757863](https://doi.org/10.5281/zenodo.25757863)
- All versions: [doi:10.5281/zenodo.25757862](https://doi.org/10.5281/zenodo.25757862)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/ancient-gas/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
