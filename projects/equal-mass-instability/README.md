# Every Planar Equal-Mass Relative Equilibrium Is Spectrally Unstable

## Result

A relative equilibrium of the Newtonian n-body problem is a configuration of point masses that rotates rigidly about its center of mass. Moeckel asked whether linear stability of such a motion requires one dominant mass (Problem 15 in the list of Albouy, Cabral and Santos, 2012). The equal-mass case is the first test. Roberts (1999) proved that every planar equal-mass relative equilibrium is unstable when n ≥ 24,306.

The answer for equal masses is complete. For every n ≥ 3, every collision-free planar relative equilibrium of n equal masses is spectrally unstable. As a corollary, stability for general positive masses needs the masses to stay a uniform distance away from equal, with an explicit bound for every n ≥ 10.

A positive kernel built from the Bessel function J₀ excludes every n ≥ 10 without listing configurations. For n = 8 and 9, an argument on triples of bodies is certified by exact rational and integer Bernstein arithmetic. For 3 ≤ n ≤ 7, published configuration counts and outward-rounded interval arithmetic certify all 34 configuration classes.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25459110](https://doi.org/10.5281/zenodo.25459110)
- All versions: [doi:10.5281/zenodo.25459109](https://doi.org/10.5281/zenodo.25459109)
- [PDF](paper/main.pdf) and LaTeX source ([main.tex](paper/main.tex))
- [Certificates](paper/verifier/): what each script verifies

The `paper/` folder matches the Zenodo archive.

## Run the certificates

The certificates need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/equal-mass-instability/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/equal-mass-instability/paper/verifier/replay.sh
```

A passing run ends with `ALL CERTIFICATES PASSED`. It takes about 12 seconds.

The certificates cover the finite cases and the numerical inequalities. They do not prove the theorem. The paper proves it.
