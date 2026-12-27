# The sharp Hölder threshold for pathwise uniqueness of normally reflected Brownian motion in dimensions three and higher

## Result

Normally reflected Brownian motion in a bounded C^{1,1/2} domain has pathwise uniqueness and a strong solution from every start. For each dimension d at least 3 and each 0 < gamma < 1/2, this paper constructs a bounded C^{1,gamma} domain in R^d with no strong solution from any start.

Bass and Burdzy proved uniqueness for gamma above 1/2 and stated in 2008 their belief that their theorem is sharp. These examples agree with that belief. In the examples, the conditional law of the reflected path given its Brownian driver has no atoms almost surely.

The paper also gives an integral criterion for concave normal moduli bounded above by a positive power. Its sufficient direction holds for d at least 2 and its converse for d at least 4. The converse for general such moduli in dimension three remains open.

The literature search was incomplete. This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25682755](https://doi.org/10.5281/zenodo.25682755)
- All versions: [doi:10.5281/zenodo.25682754](https://doi.org/10.5281/zenodo.25682754)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/reflected-brownian-threshold/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
