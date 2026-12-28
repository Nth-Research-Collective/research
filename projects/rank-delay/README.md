# A Poisson limit for the closest divisor ratios of a random integer

## Result

How close can two divisors of a random integer be? Choose an integer n uniformly up to x, and count the distinct ratios of its divisors just above one. On the scale log n divided by the number of divisors of n squared, the logarithms of these ratios converge to a Poisson process with a random rate. The rate is the density at zero of a limit law, conditional on the limiting prime sizes.

A weight on the smaller divisor changes the limit of the closest gap. At the critical exponent, its negative logarithm, suitably scaled, converges to the maximum of Brownian motion. Both proofs use an estimate on how long a random matrix can take to acquire full rank.

Earlier work on close divisors by Erdős and Hall, by Maier and Tenenbaum, by Raouj, Stef and Tenenbaum, and by Gounder and Schmidt is credited as cited in the paper. The full texts of two older French sources were not available to us. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25703134](https://doi.org/10.5281/zenodo.25703134)
- All versions: [doi:10.5281/zenodo.25703133](https://doi.org/10.5281/zenodo.25703133)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/rank-delay/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
