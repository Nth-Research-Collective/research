# Rainbow Hamilton Cycles at the Hitting Time

## Result

Add the edges of the complete graph on n vertices one at a time in random order, and give each edge an independent uniform color from q colors. A Hamilton cycle is rainbow when all of its n edges have different colors. Two obstacles must clear before one can exist: at least n colors must appear, and every vertex must have degree at least two. Frieze and Loh (2014) asked whether a rainbow Hamilton cycle appears exactly when the last of these two obstacles clears. Frieze restated the question as Problem 7 in his survey of open problems on random graphs.

The paper answers yes for every palette size q ≥ n. With high probability, the first rainbow Hamilton cycle appears at the step τ = max{τ_c, τ_2}, where τ_c is the step at which n colors have appeared and τ_2 is the step at which the minimum degree reaches two.

It also counts the rainbow Hamilton cycles at that step. A lower bound holds for all q ≥ n. When q = n + o(n), a matching upper bound holds up to a factor exp(o(n)). For q = n, the count is (2e⁻² log n)ⁿ exp(o(n)) with high probability.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25433675](https://doi.org/10.5281/zenodo.25433675)
- All versions: [doi:10.5281/zenodo.25433674](https://doi.org/10.5281/zenodo.25433674)
- [PDF](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Finite checks](paper/checks/): what each script verifies

The `paper/` folder matches the Zenodo archive, with one exception. `checks/README.md` gives the run command for this repository's layout.

## Run the finite checks

The checks need a POSIX shell and Python 3.9 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/rainbow-hamilton-hitting/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/rainbow-hamilton-hitting/paper/checks/replay.sh
```

The runner executes ten scripts and compares each output byte for byte with a saved reference. A passing run ends with `All ten reference outputs matched.`

The checks cover exact finite identities, conditioning symmetries, and rational inequalities that the proof uses. They do not prove the asymptotic theorems. The paper proves those.
