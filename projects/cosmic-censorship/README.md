# Strong cosmic censorship fails for smooth Einstein-Maxwell data with a positive cosmological constant

## Result

Penrose's strong cosmic censorship conjecture says that, for generic initial data, the maximal globally hyperbolic development cannot be extended. Cardoso, Costa, Destounis, Hintz and Jansen (2018) and Dias, Reall and Santos (2018) predicted, from linear perturbations, that the conjecture fails for charged black holes in a universe with a positive cosmological constant.

The paper proves this for the full Einstein-Maxwell equations, without symmetry. For every Λ > 0 and every finite k ≥ 2 there is a nonempty open set of smooth initial data on S¹ × S² whose maximal developments all extend to the future, with metric and field of class C^k, as solutions of the same equations. So the C² formulation of the conjecture fails for smooth data, and so do the formulation of Christodoulou and the C⁰ formulation, which demand more.

The data are close to those of a Reissner-Nordström-de Sitter black hole whose three horizons nearly coincide. The open set depends on k. The cases of vacuum, of Λ = 0 and of rough data are not covered. The paper credits earlier linear work and records which steps are known.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25663791](https://doi.org/10.5281/zenodo.25663791)
- All versions: [doi:10.5281/zenodo.25663790](https://doi.org/10.5281/zenodo.25663790)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

The proof is in the paper. There is no computer check of the proof. From the repository root, run:

```sh
(cd projects/cosmic-censorship/paper && shasum -a 256 -c SHA256SUMS.txt)
```

A passing run prints `OK` for `paper.pdf` and `paper.tex`.
