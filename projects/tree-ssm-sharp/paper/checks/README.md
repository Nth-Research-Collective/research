# Finite checks

`check_tree_ssm.py` uses Python 3.10 or later and the standard library only. It reads no datasets and makes no network requests. All proof checks use exact rational arithmetic, with no floating point, and raise `ArithmeticError` on failure, so they also run under `python3 -O`. A passing run ends with `ALL CHECKS PASSED.` It takes about 5 seconds on an M1 Max.

The script checks:

1. The numerical constants used in the analytic case for vertices with 62 or more children.
2. The finite certificate for vertices with 1 to 61 children: 307,684 exact rational boxes.
3. An independent certificate for the same range that uses no grid in the third variable.
4. Small exact cases: dynamic programming on 3-colored paths, the sharpness example of Corollary 2, and the worked instance in Section 1.

These checks do not establish the theorem. The paper proves the analytic case and every reduction to the finite inequality.
