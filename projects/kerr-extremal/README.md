# Kerr is extremal among stationary axisymmetric black holes in matter with pressure

## Result

Take a stationary, axisymmetric, asymptotically flat space-time with one or more black holes on the axis and regular matter in circular motion around them. The matter may have pressure. For a perfect fluid with any rotation law, the only energy condition is that the energy density is at least the pressure and that the pressure is not negative.

Compare a hole of such a space-time with the Kerr hole that has the same angular velocity and the same product of surface gravity and area. The paper proves that this Kerr hole exists. Among all these holes, the slowly rotating Kerr hole has the least total mass. If the axis has no conical singularity at one pole of the hole at least, it also has the least area and the largest surface gravity. The bounds hold for every hole of a system with several holes on the axis.

If equality holds, the hole is alone, and the lapse, the circumference function and the frame dragging are those of the Kerr hole. If the matter is a perfect fluid, the exterior is Kerr. This is proved also for matter that touches the horizon or the axis. The bounds and the equality case extend to matter that also moves in the meridional planes, under a condition that contains the fluxes of this motion.

The proof does not use a computer. Seven short programs test identities of the paper. This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25644880](https://doi.org/10.5281/zenodo.25644880)
- All versions: [doi:10.5281/zenodo.25642967](https://doi.org/10.5281/zenodo.25642967)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex), figure [region.pdf](paper/region.pdf))

## Run the checks

From the repository root:

```sh
(cd projects/kerr-extremal && shasum -a 256 -c SHA256SUMS.txt)
sh projects/kerr-extremal/replay.sh
```

A passing run ends with `REPLAY PASSED: all seven programs ran.` It takes about 30 seconds and needs `sympy` and `numpy`.

---

# Kerr is extremal among stationary axisymmetric black holes in matter with pressure

This folder holds the programs that go with the paper `paper/paper.pdf`. The proof does not use them. They test identities of the paper on random exact data, and one integral identity on the Kerr holes.

| Program | What it tests | Control that must fail | Time |
|---|---|---|---|
| `field_equations.py` | the source terms a, b, q (2.2) against the full Einstein tensor | wrong null vector, wrong combination for q | 3 s |
| `twist_equation.py` | the equation (8.5) for the twist quotient | wrong constant | 1 s |
| `stress_identity.py` | the frame equations, the exterior derivatives and the divergence of the stress tensor (Section 5), with pressure | wrong coefficient in the response equation, wrong curvature constant | 3 s |
| `killing_currents.py` | the three Killing currents (Lemma 7.5), with pressure | wrong sign | 3 s |
| `kerr_response.py` | response equation, boundary values and constants together on Kerr holes, with and without the point source at the pole (Lemma 5.2) | two wrong coefficients in the response equation, two wrong constants, point source left out | 2 s |
| `multiplier_identities.py` | the two pointwise identities of Section 12, for (12.9) and (12.12), with pressure | one wrong coefficient in each | 4 s |
| `noncircular_reduction.py` | the equations (13.3) and the mixed components against the full Ricci tensor, for matter that also moves in the meridional planes | term with the circulation left out, wrong sign | 13 s |

Run each one with Python 3, for example `python3 programs/field_equations.py`. They need `sympy`, and `kerr_response.py` also needs `numpy`. Times are for one laptop.

The programs do not test limits, function spaces or estimates.

Author: Ian D'Ambrosio, Nth Research Collective. The author accepts full responsibility for the paper and the programs. The paper has not been peer reviewed.
