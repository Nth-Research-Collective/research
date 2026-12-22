# Rotating dust stars do not exist in regular circular spacetimes

## Result

In 2010 Pfister asked whether isolated rotating dust stars can exist in general relativity. The paper proves nonexistence for stationary, axisymmetric, asymptotically flat spacetimes on R^4 with a regular axis. It assumes a global adapted Cartesian chart in which the metric is W^{2,p}_loc with p > 3. The planes orthogonal to the stationary and axial Killing fields must be tangent to the surfaces of constant time and azimuth. The axial orbits must be spacelike off the axis, so there are no closed azimuthal causal curves.

In this class, dust of nonnegative density moving along the Killing orbits forces the spacetime to be Minkowski. The rotation law, shape and number of bodies are arbitrary. The density can jump across a surface, but surface layers are excluded.

With the stated field and horizon hypotheses, the same argument forces charged dust to be static and extremal and excludes equilibrium of two nondegenerate black holes.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25511576](https://doi.org/10.5281/zenodo.25511576)
- All versions: [doi:10.5281/zenodo.25511575](https://doi.org/10.5281/zenodo.25511575)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/rotating-dust-stars/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/rotating-dust-stars/paper/checks/replay.sh
```

A passing run ends with `37/37 checks passed`.

The checks cover the algebra in exact arithmetic. They do not check the analytic steps. The paper proves them.
