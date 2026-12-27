# A first moment criterion for Maxwell density jumps in hard-core fluids with competing interactions

## Result

When does a Maxwell double tangent give a density jump at long but finite range? Goel (2026, [doi:10.5281/zenodo.25659803](https://doi.org/10.5281/zenodo.25659803)) proved persistence for a class of finite-range hard-core references under a quadratic separation condition. This paper treats a hard core in dimension at least two, a finite-range Kac attraction and a bounded, integrable, radially nonincreasing repulsion.

If the repulsion has finite first spatial moment, the jump persists at every sufficiently large finite range, and both densities converge to the contacts. If the moment diverges, the pressure is continuously differentiable in log activity at every finite range and strength.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25677584](https://doi.org/10.5281/zenodo.25677584)
- All versions: [doi:10.5281/zenodo.25677583](https://doi.org/10.5281/zenodo.25677583)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/maxwell-density-jump/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
