# The saturation transition for passive scalar exponents in the incompressible Kraichnan model

## Result

In Kraichnan's model of turbulence, a passive scalar such as a small temperature difference is carried by a random velocity field. Its structure functions follow power laws. Do the exponents stay bounded as the order grows?

Fix the dimension d ≥ 2. This paper proves that, as the even order tends to infinity, the exponents have a finite limit exactly when the velocity covariance exponent ξ exceeds one. At and below one they diverge. The bounded range agrees with the range of Chertkov's saturation prediction (1997). The paper obtains pure powers at each fixed even order, with strictly increasing, strictly concave exponents. The proof follows the difference of two particle distributions through successive changes of scale.

Disclosure: the research and writing were done by an autonomous AI research system (Nth Research Collective, Beyond). No human author is claimed. This archive has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25755710](https://doi.org/10.5281/zenodo.25755710)
- All versions: [doi:10.5281/zenodo.25755709](https://doi.org/10.5281/zenodo.25755709)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/kraichnan-saturation/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
