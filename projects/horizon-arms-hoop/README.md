# Black-hole horizons in four spacetime dimensions have at most two long arms, and time-symmetric horizons obey the hoop bound β < 121 M

## Result

A horizon is swept out by disjoint circles. The Birkhoff invariant β is the least length bound that such a sweep needs. Gibbons proposed β ≤ 4πM for a horizon of mass M, and Mantoulidis and Schoen showed that the constant 4π is too small.

The paper shows that every component of the outermost minimal surface in time-symmetric asymptotically flat data with nonnegative scalar curvature has β < 121 M. It needs no symmetry or convexity condition. The best constant is at least 13.19.

It also shows that a spherical stable marginally outer trapped surface under the dominant energy condition can have two long thin arms, but never three.

The proofs have not been checked by a human specialist. This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25583787](https://doi.org/10.5281/zenodo.25583787)

## Files

- [PDF](horizon-arms-hoop.pdf) and [LaTeX source](horizon-arms-hoop.tex)
- [verify.py](verify.py): numerical constants in rational arithmetic
- [verify_crossing.py](verify_crossing.py): the order of crossings in the crossing lemma, and length tests

## Run the checks

The scripts need Python 3. They use the standard library only. From this folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
python3 verify_crossing.py
```

The proofs do not depend on these scripts.
