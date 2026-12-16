# Knotted encounters and late returns in the Newtonian three-body problem

## Result

When three equal masses scatter under exact Newtonian gravity, one body's path can tie a knot in space during a single close encounter. The paper certifies two distinct knot types, a trefoil and a knot of determinant 5, on sets of positive incoming flux. The knot is fixed during the first close visit, before any long excursion.

For the knotted encounters, the probability of a finite first return after time t lies between explicit multiples of t^(-2/3), with no cutoff on incoming angular momentum. Knotted visits with no return also have positive probability. Remote excursion windows of width d follow a two-sided d t^(-5/3) law. These powers were predicted from heuristics and simulations (Hut 1993; Shevchenko 2010; Manwadkar, Kol, Trani and Leigh 2021). The paper gives rigorous two-sided bounds for the exact flow.

The paper also proves a flux bound for nearly radial binaries, an inverse-cube concentration bound for bound motion, and a period bound on the complexity of knots traced by periodic orbits.

## Paper and verification

- Publication and permanent archive: [doi:10.5281/zenodo.25309037](https://doi.org/10.5281/zenodo.25309037)
- [Finite certificates and proof supplements](verification/)

## Verify the result

From the repository root, run:

```bash
sh projects/gravity-knots/verification/REPLAY.sh
```

The script downloads the published certificate ZIP from Zenodo and checks SHA-256 sums before it runs the replay.
It needs `uv` and a C++17 compiler available as `g++`.
If the download fails, download the ZIP from the Zenodo record and pass its path as an argument.

```bash
sh projects/gravity-knots/verification/REPLAY.sh /path/to/gravity-knots-certificates-v1.zip
```

[Certificate inventory](verification/CERTIFICATES.md) lists the proof inputs, dependencies, and scope.
