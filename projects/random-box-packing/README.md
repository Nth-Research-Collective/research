# The jamming law for random sequential adsorption of parallel boxes and fixed planar polygons

## Result

In random sequential adsorption, shapes arrive at random places and times and stay if they do not overlap earlier shapes. How fast does the covered fraction approach its jamming value? Heuristic arguments, attributed to Swendsen in the accounts the paper follows, predicted a deficit of order (log t)^(d-1)/t for parallel cubes. This paper proves the logarithmic law for parallel cubes in every dimension d.

For any finite mixture of axis-parallel boxes in R^d, the coverage deficit is asymptotic to C (log t)^(d-1)/t with 0 < C < infinity. For individual species the paper gives the exponential rate and all power and logarithmic exponents from the side lengths and proposal probabilities. For translates of a fixed planar convex polygon, the deficit is asymptotic to C (log t)/t for parallelograms and C t^(-1/2) for every other polygon. The paper also gives Poisson limits for the late acceptances and the corresponding Frechet laws for the time to saturation on large tori.

The unit segment case is Renyi's classical parking problem. Earlier one-dimensional results, simulations and predictions are credited as in the paper. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25681197](https://doi.org/10.5281/zenodo.25681197)
- All versions: [doi:10.5281/zenodo.25681196](https://doi.org/10.5281/zenodo.25681196)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/random-box-packing/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
