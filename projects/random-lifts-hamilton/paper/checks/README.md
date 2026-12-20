# Finite checks

Run from this folder with `sh replay.sh`. The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. Each script's output is compared byte for byte with `reference/`. A passing run ends with `PASS   All five reference outputs matched.`

| Script | What it checks | Paper |
|---|---|---|
| `lift_checks.py` | The nonbacktracking matrix, its row sums, and the BEST-formula path count of Lemma 2 against brute force, including three parallel edges and the doubled triangle | Sections 1-2 |
| `count_checks.py` | The exact expected number of Hamilton cycles in small lifts | Section 3 |
| `planting.py` | Ordinary lift enumeration against the planted two-cover law, contraction of common paths and separate completions, including identical covers | Sections 4-5 |
| `limits.py` | A closed form for the joining lemma, the overlap law for growing inventories, the closed-form mean constant against the integer kernel, and the odd-cycle variance series through length 61 | Sections 2, 4, 6, 7 |
| `ham_exact.py` | Exact counts of all Hamilton cycles in small lifts of K4 and of three parallel edges: raw first and second moments against the leading asymptotic terms | Section 7 |

Integer counts, rational identities and exhaustive enumerations are exact. Printed decimal ratios, asymptotic terms and the series in `limits.py` use floating point. These checks do not prove the asymptotic theorems. The paper proves them.
