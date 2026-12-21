# A 22-color automatic coloring avoids double triples, and a binary automatic coloring avoids double quadruples

## Result

Brown, Jungić and Poelstra asked in 2013 whether every finite coloring of the positive integers contains a monochromatic double three-term arithmetic progression. It does not. A 68-automatic coloring with 22 colors avoids these progressions. The paper also gives a two-state 9-automatic binary coloring that avoids monochromatic double four-term progressions, which proves the binary clause of their Conjecture 2.

The input tables for the 22-color construction come from Chunqing Liu and Chuyu Liu ([Hexagon 2612.04047v1](https://hexagonmath.org/abs/2612.04047v1), CC BY 4.0). Lean 4 checks both infinite constructions.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25489500](https://doi.org/10.5281/zenodo.25489500)
- All versions: [doi:10.5281/zenodo.25489499](https://doi.org/10.5281/zenodo.25489499)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the scripts verify

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/double-progressions-automatic-coloring/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/double-progressions-automatic-coloring/paper/checks/replay.sh
```

A passing run ends with the line `Controls: 10912 local ranks, digit and descent checks, four corruptions rejected`.

The Python checks cover every finite certificate by exact computation. They do not prove the infinite result. The paper proves it, and the Lean build in `paper/checks/lean/` checks it. See `paper/checks/README.md`.
