# A Finite Logistic Bandit Refutes a Published Information-Ratio Bound and Fixes the Exact Slope Exponents

## Result

Information-ratio bounds are a standard way to prove that Thompson sampling has low regret. For logistic bandits, Gouverneur, Oechtering and Skoglund (TMLR, 2026) published a bound on the information ratio that does not grow with the slope of the logistic link. Earlier versions of the claim appear in Gouverneur, Rodríguez-Gálvez, Oechtering and Skoglund (2025) and as Conjecture 1 of Dong and Van Roy (2018).

The bound is false. An explicit instance with d = 4097, slope β = 512 and horizon T = 2^160 meets every hypothesis, yet its first-round Thompson-sampling information ratio exceeds 2^179/2880 and every policy has Bayesian regret above T/4. The paper also locates the step that fails in the published proof. The case where the parameter set lies inside the action set is not affected.

The paper then settles the negative optimal log-odds conjecture of Dong, Ma and Van Roy (2019). For priors with constant optimal score s, the sharp exponent of e^{cβ} is b(s) = (1−s)/4 + min(s, 0). In fixed dimension the exponential dependence disappears: the sharp slope scaling is β^{(d−2)/4} for d ≥ 3, up to logarithms.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25465103](https://doi.org/10.5281/zenodo.25465103)
- Version 2 corrects Theorem 1(c): it now compares against Theorem 5 as published in TMLR (02/2026), where beta sits outside the inner square root. The same finite witness exceeds that bound by a factor above 2^58. Version 1 compared against an earlier author-hosted form of the bound.
- All versions: [doi:10.5281/zenodo.25464225](https://doi.org/10.5281/zenodo.25464225)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/logistic-bandit-counterexample/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/logistic-bandit-counterexample/paper/checks/replay.sh
```

A passing run ends with `ALL CHECKS PASSED`.

The checks cover the finite witness bounds and certificates in exact rational arithmetic. They do not prove the theorems. The paper proves them.
