# Time-symmetric black hole horizons satisfy the hoop inequality β < 25M, and no constant below 13.94 suffices

## Result

Thorne's hoop conjecture says that a horizon forms when a mass M is compressed into a region whose circumference in every direction is at most about 4πM. Gibbons gave it a precise form: a horizon in asymptotically flat data of mass M can be swept out by disjoint circles of length at most 4πM. Mantoulidis and Schoen showed in 2014 that the constant 4π is too small, already for time-symmetric data with nonnegative scalar curvature.

Let C* be the best constant for the components of the outermost minimal surface in such data. The paper proves 13.940 < C* < 24.9991. The earlier bounds were 13.195 and 121. The exact value of C* remains unknown. The proofs are computer-assisted: finitely many inequalities between explicit functions are proved with exact rational arithmetic and with interval arithmetic.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25621809](https://doi.org/10.5281/zenodo.25621809)
- All versions: [doi:10.5281/zenodo.25621808](https://doi.org/10.5281/zenodo.25621808)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- It improves the constant 121 of an earlier paper, [doi:10.5281/zenodo.25583787](https://doi.org/10.5281/zenodo.25583787). That paper has a second result that this paper does not replace.

The `paper/`, `upper/` and `lower/` folders match the Zenodo archive.

## Run the checks

From the repository root:

```sh
(cd projects/horizon-hoop-limits && shasum -a 256 -c SHA256SUMS.txt)
sh projects/horizon-hoop-limits/replay.sh
```

A passing run ends with `REPLAY PASSED (quick runs).` The two long runs (about 3.5 and 15 minutes) are optional: `FULL=1 sh projects/horizon-hoop-limits/replay.sh`.
The programs prove the numerical statements (C1) to (C5). The paper proves by hand that they imply the bounds. They do not prove the theorem.

---

# Bounds for the hoop constant of time-symmetric horizons

These programs prove the numerical statements (C1) to (C5) of the paper
"Time-symmetric black hole horizons satisfy the hoop inequality beta < 25M, and no constant below 13.94 suffices".

The paper proves by hand that these statements imply 13.940 < C* < 24.9991.
The programs do not check that part.

## Install

Python 3.10 or later, and

    pip install numpy scipy python-flint

Tested with numpy 2.4.3, scipy 1.18.0 and python-flint 0.9.0.

## Run

| Command | Statement | Time |
|---|---|---|
| `cd upper; python intervals.py` | test of the interval arithmetic | 1 s |
| `cd upper; python ray_bound.py` | (C1), (C2), (C3) | 24 s |
| `cd upper; python level_bound.py first 2` | (C4), first set | 3.5 min |
| `cd upper; python level_bound.py second 4` | (C4), second set | 15 min |
| `cd upper; python level_bound.py ends 1` | (C4), third set | 35 s |
| `cd lower; python check_metric.py 4` | (C5) | 21 s |

The last number is the number of worker processes. The times are for a laptop with ten cores that was shared with other work.
Each program prints a line that starts with `proved`, or it stops with `NOT PROVED` and a nonzero exit code.

## Controls

These runs change one input. The first six must stop with `NOT PROVED`.
The last one must print a much smaller lower bound, because the gradient bound kappa grows.
For the third set of (C4) the control still passes, because the slack there is large.

    cd upper; python ray_bound.py --control
    cd upper; python level_bound.py first --control
    cd upper; python level_bound.py second --control
    cd lower; python check_metric.py --corrupt-z
    cd lower; python check_metric.py --corrupt-v
    cd lower; python check_metric.py --corrupt-glue
    cd lower; python check_metric.py --corrupt-d

## Files

- `upper/ray_barrier.json`: coefficients of the function L in the body barrier lemma.
- `upper/ray_points.json`: the 1971 points of the finite list lemma.
- `upper/level_certificate.json`: cells in the (t,T) plane, each with 16 coefficients of U and the four numbers q1, q2, q3, q4.
- `lower/certificate.json`: integer coefficients of the metric and of the functions d_1, d_2, d_3.

The certificates were found by floating-point optimisation. The programs do not trust them, and each inequality is proved again.
