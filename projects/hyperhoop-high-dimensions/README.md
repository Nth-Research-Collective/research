# Hyperhoop Bounds Fail in Dimensions D ≥ 7 and Shortest-Geodesic Horizon Bounds Fail in High Dimensions

## Result

Cvetič, Gibbons and Pope (2011) proposed higher-dimensional horizon inequalities that bound the shortest closed geodesic, the volume and the cut perimeter of a black hole horizon by its energy. The paper shows that three of them fail: the shortest-geodesic energy bound (Conjecture 4) in all sufficiently large spacetime dimensions, the shortest-geodesic volume bound (Conjecture 5) in all sufficiently large even dimensions, and the hyperhoop conjecture (Conjecture 6) in every fixed odd dimension D ≥ 7.

The constructions also violate the volume and hyperhoop inequalities in the opposite parities: in all sufficiently large odd D for the volume inequality and in every fixed even D ≥ 8 for the hyperhoop inequality. Low fixed dimensions for Conjectures 4 and 5, and non-nested balanced cuts in D = 5 and 6, remain open.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25468285](https://doi.org/10.5281/zenodo.25468285)
- All versions: [doi:10.5281/zenodo.25468284](https://doi.org/10.5281/zenodo.25468284)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/hyperhoop-high-dimensions/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/hyperhoop-high-dimensions/paper/checks/replay.sh
```

A passing run ends with the line `All exact rational and symbolic checks passed.`

The checks cover finite claims by exact computation. They do not prove the theorems. The paper proves them. An optional audit script needs SymPy and is not part of the replay.
