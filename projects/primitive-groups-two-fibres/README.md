# Primitive permutation groups synchronize every singular map with at most two nonsingleton fibres

## Result

Araújo, Bentz, Cameron, Royle, and Schaefer (2016) asked in Problem 9.4 whether every primitive permutation group synchronizes every transformation of kernel type (p,q,1,…,1) with p,q > 1. The answer is yes. Every primitive permutation group on a finite set synchronizes every singular map with at most two nonsingleton fibres, so the monoid it generates with the map contains a constant map. This extends the earlier cases q ≤ 3 and p ≥ 1 + q(q−1)/2. The other family in Problem 9.4, kernel type (2,…,2,1,…,1) with many classes of size two, remains open.

The main theorem is also checked end to end in Lean 4 against a separately compiled statement.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25489443](https://doi.org/10.5281/zenodo.25489443)
- All versions: [doi:10.5281/zenodo.25489442](https://doi.org/10.5281/zenodo.25489442)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the scripts verify

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/primitive-groups-two-fibres/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/primitive-groups-two-fibres/paper/checks/replay.sh
```

A passing run ends with the line `PASS: degree-9 grid`.

The Python checks cover small controls and a degree-9 example by exact computation. They do not prove the theorem. The paper proves it, and the Lean build in `paper/checks/lean/` checks the proof. The Lean build needs Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. See `paper/checks/README.md`.
