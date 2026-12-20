# Exact Verification Package: Spectral Instability of Planar Equal-Mass Relative Equilibria

Prepared by Nth Research Collective.

This package contains the self-contained Python 3 standard-library certificates accompanying the manuscript *"Every planar equal-mass relative equilibrium is spectrally unstable"*.

## Requirements

- Python 3.10 or later (uses only the Python standard library: `fractions`, `math`, `collections`, `itertools`, `time`).
- Zero third-party dependencies.
- Typical runtime: 10 to 20 seconds on a single CPU core.

## Usage

Run every certificate with one command:

```bash
python3 verify_all.py
```

Exit code `0` confirms that every certificate passed. Individual components may also be run directly:

```bash
python3 check_examples.py
python3 check_small_cc.py
python3 check_bessel.py
python3 check_triangles.py
```

## File Manifest and Theorem Mapping

| File | Role in Proof | What Is Certified |
|---|---|---|
| `verify_all.py` | Master entry point | Runs all four verification modules in order and reports total runtime (works with `python3 -I -B verify_all.py`). |
| `check_examples.py` | Section 1 & Section 6 | Exact traces $T_1 = 2, T_2 = -7$ for the $n=3$ equilateral triangle; certified bracket $\sum r_{ij}^{-3} \in (6.19941314, 6.19941315) < 6.5$ for the $n=8$ centered regular heptagon; exact rational inequality $290n/(200n+863) \ge 2900/2863$ for the unequal-mass corollary. |
| `check_small_cc.py` | Section 3 ($3 \le n \le 7$) | Outward-rounded integer interval arithmetic ($S = 10^{26}$) proving existence of 34 distinct central configurations via strict Banach contraction on $R = 10^{-10}$ boxes, pairwise disjoint inertia enclosures (exhausting the counts $2, 4, 5, 9, 14$), and strict violation of $T_1 \ge 0$, $T_2 \ge 0$, or $T_1^2 - T_2 \ge 0$ (all upper bounds $\le -0.484$). |
| `check_bessel.py` | Section 4 ($n \ge 10$ and $n = 8, 9$ bounds) | Exact integer Bernstein positivity of the truncated degree-203 polynomials for $K_{10}, K_9, K_8$ on $[0, 8]$, the four outer intervals $[0, 0.86]$, $[0, 1]$, $[4.6, 8]$, the tail $r \ge 8$, and the negative slope of $B_{10}(n)/n$. |
| `check_triangles.py` | Section 5 ($n = 8, 9$) | Exact integer Bernstein positivity of the two $n=8$ minorants $P, Q$ (degrees 210 and 215) and exact rational Laurent + 3D tensor-product Bernstein subdivision with boundary multipliers proving $(rst)^{10} \Psi(r,s,t) > 0$ on $a_n \le r \le s \le t \le 4.6$, $t \le r+s$ (808 visited boxes for $n=8$, 198 for $n=9$). |
| `dual_data.py` | Section 5 data | Exact integer coefficient tables `FITS` and `DUALS` used by `check_triangles.py`. |

## Arithmetic Guarantee

No floating-point arithmetic enters any proof check. Every check uses exact Python arbitrary-precision integers (`int`), exact rationals (`fractions.Fraction`), or outward-rounded integer intervals with verified integer square-root bounds (`math.isqrt`).
