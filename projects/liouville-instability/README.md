# The Liouville property of Cayley graphs is not stable under a change of generators

## Result

A Cayley graph is Liouville if all its bounded harmonic functions are constant. The stability problem asks whether this property depends on the finite symmetric generating set of the group. The question goes back to Varopoulos and to Kaimanovich and Vershik in the early 1980s, and Saloff-Coste recorded it in 2004.

The paper shows that the property does depend on the generating set. There is a finitely generated group on which the Liouville property is lost when one involution is added to a finite symmetric generating set, and is gained when one involution is added to another one.

More generally, let B be any countable union of relatively closed subsets of (0, 1). The paper builds a group with nine generating involutions such that the random walk with weight p/32 on the first one and (1 − p)/32 on each of the others is non-Liouville exactly for p in B. No other sets can occur, because asymptotic entropy is upper semicontinuous. The groups are built for this purpose. The paper proves the result by hand, and one step is a probabilistic existence argument. The strong Liouville property is not considered.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25663616](https://doi.org/10.5281/zenodo.25663616)
- All versions: [doi:10.5281/zenodo.25663615](https://doi.org/10.5281/zenodo.25663615)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

The proof is in the paper. There is no computer check. From the repository root, run:

```sh
(cd projects/liouville-instability/paper && shasum -a 256 -c SHA256SUMS.txt)
```

A passing run prints `OK` for `paper.pdf` and `paper.tex`.
