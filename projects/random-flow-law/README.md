# One diffusing tracer's path law determines the law of a bounded incompressible random flow on a torus

## Result

What can one tracer tell us about a random velocity field? On a flat torus, fix a positive diffusivity, a starting point and a finite positive observation time. The distribution of the continuous path of a diffusing tracer determines the entire space-time law of a uniformly bounded incompressible random field, up to null sets. The proof reweights paths that wind around the torus in a short time to recover joint laws of circulations.

The result gives no statistical rate. In dimension d at least 2, estimating mean dye dissipation to worst-case expected absolute error delta can require exp(c/delta) draws with one continuous track each. Two particles in each flow need only order delta^(-(8+d)/4) draws using their starts and finishes, and this order is sharp. For the q-th moment, exactly 2q particles per draw are necessary and sufficient for a polynomial rate.

Related work on mixtures of Markov chains, random walks in random environments, bridges of a diffusion and scalar dissipation is credited as cited in the paper. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25692730](https://doi.org/10.5281/zenodo.25692730)
- All versions: [doi:10.5281/zenodo.25692729](https://doi.org/10.5281/zenodo.25692729)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/random-flow-law/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
