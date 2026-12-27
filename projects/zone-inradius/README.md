# The spherical zone-inradius conjecture for arbitrary widths and its equality cases

## Result

Cover part of a unit sphere with finitely many closed equatorial zones. The total width of the zones, plus the sum of the inradii of the leftover regions, is at least pi. The paper proves this for every sphere of dimension at least two and characterizes equality, including zones of width zero.

The proof widens the zones in proportion to their widths. A reflection bounds the speed of each moving boundary, even when its pole rotates. This turns a covering inequality of Bezdek and Schneider into a bound for the uncovered regions.

Earlier work is credited as cited in the paper: Bezdek and Schneider, Bezdek and Lángi, Polyanskii, and Jiang and Polyanskii. Goel has partial cases for small families of zones and tight frames. This proof was found independently and concurrently with that work. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25695255](https://doi.org/10.5281/zenodo.25695255)
- All versions: [doi:10.5281/zenodo.25695254](https://doi.org/10.5281/zenodo.25695254)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/zone-inradius/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
