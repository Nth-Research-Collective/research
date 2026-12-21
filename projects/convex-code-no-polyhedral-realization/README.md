# A convex neural code with no open polyhedral realization in any dimension

## Result

Kunin, Lienkaemper and Rosen (2023) asked whether every open convex neural code can be realized by interiors of polytopes. This paper answers no. It constructs a finite code with a bounded open convex realization in R^3 and no open polyhedral realization in any finite dimension, and so refutes their conjecture on codes below representable oriented matroids.

Six pairs of disjoint convex sets force linear dependencies among their separators. These force six central projections whose composition acts as an infinite-order rotation on a bounded planar section. The section must be an open ellipse, which rules out polyhedrality. An exact predicate generator specifies the code, and a separate checker verifies the finite data.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25471660](https://doi.org/10.5281/zenodo.25471660)
- All versions: [doi:10.5281/zenodo.25471659](https://doi.org/10.5281/zenodo.25471659)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the scripts verify

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/convex-code-no-polyhedral-realization/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/convex-code-no-polyhedral-realization/paper/checks/replay.sh
```

A passing run ends with the line `PASS: exact predicates, incidence certificate, and four corruption controls`.

The checks cover finite claims by exact computation. They do not prove the theorems. The paper proves them.
