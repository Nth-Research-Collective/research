# Predetermined-Step Stochastic Gradient Descent Has Exact Last-Iterate Exponent

## Result

With no noise, gradient descent with well-chosen long steps converges at the silver rate n^{−p}, where p = log₂(1+√2) (Altschuler and Parrilo, 2023). With large noise, Grimmer and Shen (October 2026) found the exact last-iterate behaviour of SGD with predetermined steps. The regimes in between were open.

This paper settles all of them. For convex objectives with 1-Lipschitz gradient, starting distance at most 1, and unbiased gradient noise with variance at most n^{−2α}, the best predetermined step schedule makes the expected last-iterate error decay like n to the power

    −min{ p, (p + (2p−2)α)/(2p−1), α + 1/2 }.

This holds for every α ≥ 0, for nonnegative schedules and for schedules with negative steps. Between the statistical regime (α ≤ 1/2) and the noiseless regime (α ≥ p) there is a third exponent, so plain SGD with predetermined steps, without averaging or momentum, loses a polynomial factor there. The lower-bound proof is self-contained.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25464064](https://doi.org/10.5281/zenodo.25464064)
- All versions: [doi:10.5281/zenodo.25464063](https://doi.org/10.5281/zenodo.25464063)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/sgd-last-iterate-exponent/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/sgd-last-iterate-exponent/paper/checks/replay.sh
```

A passing run ends with `ALL 6 VERIFICATION CHECKS PASSED.`

The checks cover exact identities, rational inequalities and numerical sweeps. They do not prove the theorem. The paper proves it.
