# Prescribing black hole mass fractions in spherical Einstein–Vlasov collapse

## Result

In the spherically symmetric Einstein–Vlasov system, a model of collisionless matter, one starting distribution can be built so that its final black hole mass fraction takes chosen values at any finite list of densities. The fractions can take arbitrary values in [0, 1], with dispersion at zero and capture of every particle at one. So adding matter can prevent a black hole from forming.

Limits: the data are built for the chosen densities. They start very far out. There is no explicit size threshold, and the transitions between outcomes are not described. Nothing is claimed about typical data or cosmic censorship.

Earlier related work that the paper does not cite:

- Andréasson, Kunze and Rein, [arXiv:0812.1645](https://arxiv.org/abs/0812.1645), Theorem 4.1: a black hole with an exact final radius for a special class of data.
- Andréasson and Rein, [arXiv:2410.06701](https://arxiv.org/abs/2410.06701): all matter captured for a special dust-like configuration.

Neither prescribes several fractions for one distribution.

The literature search was not exhaustive. This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25709485](https://doi.org/10.5281/zenodo.25709485)
- All versions: [doi:10.5281/zenodo.25709484](https://doi.org/10.5281/zenodo.25709484)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/vlasov-collapse/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
