# Small-time local controllability is not semialgebraic

## Result

Jean-Michel Coron asked in his 2010 ICM lecture (Open Problem 2.6) whether small-time local controllability is a semialgebraic condition on pairs of polynomial vector fields in fixed dimension and degree. It is not. In dimension 12 and degree 38 the coefficient locus of small-time locally controllable systems is not semialgebraic, even with one fixed constant input direction.

A quantified formula for a three-parameter family defines the rationals in the unit interval. A pair of rotating planes supplies the rational resonances. The steering proof uses arbitrarily small controls, exact terminal times, and arbitrary nearby initial and terminal states.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25471741](https://doi.org/10.5281/zenodo.25471741)
- All versions: [doi:10.5281/zenodo.25471740](https://doi.org/10.5281/zenodo.25471740)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the scripts verify

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/stlc-not-semialgebraic/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/stlc-not-semialgebraic/paper/checks/replay.sh
```

A passing run ends with the line `PASS all finite checks`.

The checks cover finite claims by exact computation. They do not prove the theorems. The paper proves them.
