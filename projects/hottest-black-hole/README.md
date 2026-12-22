# Schwarzschild Maximizes Temperature at Fixed Area under Energy Conditions

## Result

Visser asked in 1992 whether matter obeying the dominant energy condition can make a stationary black hole hotter than Schwarzschild at the same horizon area. The paper proves the Schwarzschild bound, κ²A ≤ π, for four-dimensional, asymptotically flat, globally hyperbolic spacetimes with a connected nondegenerate bifurcate Killing horizon. It assumes a local exterior wedge, null convergence, and G(l0,n) ≥ 0 on the bifurcation surface. In the rotating case it also assumes a commuting axial symmetry. Equality determines the Schwarzschild exterior.

The paper also gives bounds with charge and spin. For orientable, asymptotically flat static slices, it proves Heusler's mass bound for one horizon under the weak energy condition, and a scalar no-hair result with a nonnegative potential. Heusler (1993) had proved the case without a potential.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25540810](https://doi.org/10.5281/zenodo.25540810)
- All versions: [doi:10.5281/zenodo.25540809](https://doi.org/10.5281/zenodo.25540809)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): Lean 4 files

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Elan (`lake`). The first run downloads mathlib. From the repository root, run:

```sh
(cd projects/hottest-black-hole/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/hottest-black-hole/paper/checks/replay.sh
```

A passing run ends with `PASS: Lean replay`.

Lean checks only the scalar implication in the proof of the main theorem. It does not check the geometry.
