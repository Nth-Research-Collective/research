# Rotating or charged black holes can have complete interiors of positive energy if closed timelike curves are allowed

## Result

A Kerr-Newman black hole with rotation or charge does not need a singularity or matter of negative energy, if closed timelike curves are allowed behind the inner horizon. Newman gave an example with these properties in 1989.

The paper shows that in every Kerr-Newman black hole with 0 < a^2 + Q^2 <= M^2 the singularity can be replaced, in any neighbourhood, by smooth matter with the strong and dominant energy conditions. The result is geodesically complete. Its closed timelike curves fill exactly the region behind the inner horizon.

It also shows that no complete spacetime with the dominant energy condition contains the Schwarzschild black-hole region. Stability is open.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25583034](https://doi.org/10.5281/zenodo.25583034)

## Files

- [PDF](black-hole-interiors.pdf) and [LaTeX source](black-hole-interiors.tex)
- [verify_healing.py](verify_healing.py), [verify_limits.py](verify_limits.py), [verify_matter.py](verify_matter.py): checks of the explicit formulas

## Run the checks

The scripts need Python 3. They use the standard library only. From this folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify_healing.py
python3 verify_limits.py
python3 verify_matter.py
```

Each script prints its count of checks and failures. The scripts check formulas. They do not prove the theorems.
