# No Universal Torus Hoop Bound Holds in Five Spacetime Dimensions

## Result

Thorne's hoop conjecture says that a black hole forms when mass is compressed into a region whose circumference in every direction is small enough. In five spacetime dimensions, Cvetič, Gibbons and Pope proposed a version based on tori. For an apparent horizon shaped like a three-sphere, take the smallest possible largest torus over all foliations of the horizon by tori. Their Conjecture 3 says that this torus-foliation width is bounded by a universal constant times the total energy.

The conjecture is false, and so is the five-dimensional case of their Conjecture 6. For every small ε > 0 there is smooth, complete, asymptotically flat initial data in a spacetime that satisfies the strict dominant energy condition. Its outermost apparent horizon is a three-sphere whose torus-foliation width is at least π, while the total energy tends to 0. No constant can hold.

The construction joins two small Berger three-spheres through a neck of positive scalar curvature. Each half traps its own family of Hopf circles, and any foliation by nested tori must contain one large torus that separates them. The examples use a geometric matter source without stationarity, and they address nested foliations, not unrestricted sweepouts.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25459112](https://doi.org/10.5281/zenodo.25459112)
- All versions: [doi:10.5281/zenodo.25459111](https://doi.org/10.5281/zenodo.25459111)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Exact checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the exact checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/torus-hoop-5d/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/torus-hoop-5d/paper/checks/replay.sh
```

A passing run ends with `All 247 exact algebra and inequality checks passed.`

The checks cover the explicit algebra and numerical inequalities. They do not prove the theorem. The paper proves it.
