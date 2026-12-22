# Isolated stationary spacetimes satisfying the null energy condition are globally hyperbolic or totally vicious

Ian D'Ambrosio, Nth Research Collective.

Publication and permanent archive: [doi:10.5281/zenodo.25528037](https://doi.org/10.5281/zenodo.25528037) (all versions: [doi:10.5281/zenodo.25528036](https://doi.org/10.5281/zenodo.25528036)).

This paper is not peer reviewed.

| Path | Content |
|---|---|
| `paper/` | The paper (PDF and TeX), the exact checks and the numerical illustration of Appendix A |
| `lean/` | The two scalar inequalities (17) and (20) in Lean 4. See `lean/STATEMENTS.md` |

## Run the checks

From this folder:

```sh
(cd paper && shasum -a 256 -c SHA256SUMS.txt)
python3 paper/verify_time_machines.py                # standard library only
python3 paper/scalar_mode_illustration.py            # needs numpy and scipy
LEAN_PROJECT=<dir> bash lean/replay.sh
```

`<dir>` is a Lake project with the toolchain and mathlib commit named in `lean/STATEMENTS.md`.

Lean checks only these two inequalities. It does not check the geometry or the theorems. The exact checks test formulas at sample points and are not proofs. No human referee has checked the proofs.

Beyond, a research system operated by Nth Research Collective, produced this work with the author.
