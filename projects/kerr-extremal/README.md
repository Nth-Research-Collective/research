# Kerr is extremal among stationary axisymmetric black holes in matter with pressure

## Result

Take a stationary, axisymmetric, asymptotically flat space-time with one or more black holes on the axis and regular matter in circular motion around them. The matter may have pressure. For a perfect fluid with any rotation law, the only energy condition is that the energy density is at least the pressure and that the pressure is not negative.

Compare a hole of such a space-time with the Kerr hole that has the same angular velocity and the same product of surface gravity and area. The paper proves that this Kerr hole exists. Among all these holes, the slowly rotating Kerr hole has the least total mass. If the axis has no conical singularity at one pole of the hole at least, it also has the least area and the largest surface gravity. The bounds hold for every hole of a system with several holes on the axis.

The proof does not use a computer. Five short programs test identities of the paper. This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25642968](https://doi.org/10.5281/zenodo.25642968)
- All versions: [doi:10.5281/zenodo.25642967](https://doi.org/10.5281/zenodo.25642967)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex), figure [region.pdf](paper/region.pdf))

## Run the checks

From the repository root:

```sh
(cd projects/kerr-extremal && shasum -a 256 -c SHA256SUMS.txt)
sh projects/kerr-extremal/replay.sh
```

A passing run ends with `REPLAY PASSED: all five programs ran.` It takes about 15 seconds and needs `sympy` and `numpy`.

---

# Kerr is extremal among stationary axisymmetric black holes in matter with pressure

This folder holds the programs that go with the paper `paper/paper.pdf`. The proof does not use them. They test identities of the paper on random exact data, and one integral identity on the Kerr holes.

| Program | What it tests | Control that must fail | Time |
|---|---|---|---|
| `field_equations.py` | the source terms a, b, q (2.2) against the full Einstein tensor | wrong null vector | 3 s |
| `twist_equation.py` | the equation (8.5) for the twist quotient | wrong constant | 1 s |
| `stress_identity.py` | the frame equations, the exterior derivatives and the divergence of the stress tensor (Section 5), with pressure | wrong coefficient in the response equation, wrong curvature constant | 3 s |
| `killing_currents.py` | the three Killing currents (Lemma 7.5), with pressure | wrong sign | 3 s |
| `kerr_response.py` | response equation, boundary values and constants together on Kerr holes, with and without the point source at the pole (Lemma 5.2) | two wrong coefficients in the response equation, point source left out | 2 s |

Run each one with Python 3, for example `python3 programs/field_equations.py`. They need `sympy`, and the last one needs `numpy`. Times are for one laptop.

The programs do not test limits, function spaces or estimates.

Author: Ian D'Ambrosio, Nth Research Collective. The author accepts full responsibility for the paper and the programs. The paper has not been peer reviewed.
