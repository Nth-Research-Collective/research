# Timelike convergence excludes degenerate compact Cauchy horizons

Ian D'Ambrosio, Nth Research Collective.

Publication and permanent archive: [doi:10.5281/zenodo.25528540](https://doi.org/10.5281/zenodo.25528540) (all versions: [doi:10.5281/zenodo.25528539](https://doi.org/10.5281/zenodo.25528539)).

This paper is not peer reviewed.

| Path | Content |
|---|---|
| `paper/` | The paper (PDF and TeX) and exact checks of example metrics |
| `lean/` | The scalar comparison in Lean 4. See `lean/STATEMENTS.md` |

## Run the checks

From this folder:

```sh
(cd paper && shasum -a 256 -c SHA256SUMS.txt)
python3 paper/check_misner_endpoint.py
python3 paper/check_no_cold_time_machines.py    # standard library only; some checks concern examples that the paper does not use
bash lean/replay.sh <dir>
```

`<dir>` is a Lake project with the toolchain and mathlib commit named in `lean/STATEMENTS.md`.

Lean checks the conditional scalar comparison. It does not check the spacetime geometry or the theorems. The exact checks do not prove the general geometric statements.

Beyond, the research system operated by Nth Research Collective, materially assisted with this work. The author takes responsibility for all claims and proofs.
