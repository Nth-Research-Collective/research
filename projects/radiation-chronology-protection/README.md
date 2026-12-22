# Collisionless radiation from every direction excludes imprisoned Cauchy horizon generators: a classical form of chronology protection

Ian D'Ambrosio, Nth Research Collective.

## Result

Let S be a partial Cauchy surface in a four-dimensional spacetime with a C^{2,alpha} metric. Assume that collisionless massless radiation reaches each compact part of S from every direction, with intensity bounded below. Assume that all other matter satisfies the null energy condition in the domain of dependence D(S). Then no generator of a Cauchy horizon of S is imprisoned in a compact set. It follows that no closed causal curve meets the closure of D(S).

Horizons whose generators come from infinity or from a singularity are not covered. Electromagnetic and gravitational waves beyond the kinetic description are not covered.

This paper is not peer reviewed.

## Paper and archive

Publication and permanent archive: [doi:10.5281/zenodo.25536098](https://doi.org/10.5281/zenodo.25536098) (all versions: [doi:10.5281/zenodo.25536097](https://doi.org/10.5281/zenodo.25536097)).

| Path | Content |
|---|---|
| `paper/` | The paper (PDF and TeX) and file checksums |
| `lean/` | Theorem 4 (spreading of light beams) in Lean 4. See `lean/STATEMENTS.md` |
| `scripts/` | Two numerical tests of formulas. No proof depends on them |

## Run the checks

From this folder:

```sh
shasum -a 256 -c paper/SHA256SUMS.txt
python3 scripts/check_spreading.py      # needs numpy
python3 scripts/check_family.py         # needs numpy and sympy
LEAN_PROJECT=<dir> bash lean/replay.sh
```

`<dir>` is a Lake project with the toolchain and mathlib commit named in `lean/STATEMENTS.md`.

Lean checks Theorem 4 only. It does not check Theorems 1 to 3 or the relation of Theorem 4 to light beams.

Beyond, the research system operated by Nth Research Collective, materially assisted with this work. The author takes responsibility for all claims and proofs.
