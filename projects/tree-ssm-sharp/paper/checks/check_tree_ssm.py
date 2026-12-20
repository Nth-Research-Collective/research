#!/usr/bin/env python3
"""Exact rational certificate for strong spatial mixing of tree colorings at q = Delta + 1.

Python 3.10+, standard library only. Uses only exact integer/rational arithmetic
(fractions.Fraction); no floating-point arithmetic is used in any proof check,
and all checks survive `python3 -O` (explicit raises, no `assert`).

Verifies:
  1. All rational constants and inequalities in Case 1 (m >= 64) of Lemma 5.
  2. Case 2 (3 <= m <= 63) via the 307,684-box exact rational grid in (m, A, t).
  3. Case 2 (3 <= m <= 63) via a second, independent grid-free exact rational
     certificate (3,050 intervals in (m, A), exact upper bound on the unique
     maximizer of t -> t log(1/t) H(zt), no logarithm approximation).
  4. Exact finite-tree sanity checks for Theorem 1 (path q = 3, Delta = 2) and
     Corollary 2 (sharpness counterexample at q = Delta).
"""
from fractions import Fraction as F
from math import ceil


def require(flag, hint):
    if not flag:
        raise ArithmeticError(f"Verification failed: {hint}")


def ceil_grid(val, denom):
    return F(-(-val * denom // 1), denom)


def exp_upper(r):
    """Exact rational upper bound on exp(r) for 0 <= r <= 2, rounded up to 10^-8."""
    require(0 <= r <= 2, ("exp_upper range", r))
    total = term = F(1)
    for i in range(1, 14):
        term = term * r / i
        total += term
    # For k >= 14, term ratio r/k <= 2/14 = 1/7, so tail <= term * (1/7)/(1 - 1/7) = term / 6.
    return ceil_grid(total + term / 6, 10**8)


def neg_log_upper(t):
    """Exact rational upper bound on -log(t) = 2 atanh((1-t)/(1+t)) for 0 < t <= 1."""
    require(0 < t <= 1, ("neg_log_upper range", t))
    v = (1 - t) / (1 + t)
    s = sum(v ** (2 * i + 1) / (2 * i + 1) for i in range(12))
    return 2 * (s + v**25 / (25 * (1 - v * v)))


def H(x):
    return (1 - x / 2) / (1 - x) ** 2


def U(x):
    return 1 + x / 2 + x * x / (3 * (1 - x))


def K(h):
    return (1 + h) ** 2 / (4 * h)


def check_tail_constants():
    """Verify every elementary rational inequality used in Lemma 5 (m >= 64) and Case 2."""
    # Bounds on log(4) and e.
    require(neg_log_upper(F(1, 2)) * 2 < F(1387, 1000), "log 4 < 1.387")
    require(exp_upper(F(1)) < F(11, 4), "e < 11/4")
    e_lower_6 = sum(F(1, f) for f in (1, 1, 2, 6, 24, 120, 720))
    require(e_lower_6 > F(1000, 368) > F(8, 3), "1/e < 0.368 and e > 8/3")
    # Analytic tail (m >= 64) inequalities.
    c = F(1, 2) + F(1, 45)
    require(F(3, 2) + F(1, 15) < F(8, 5), "log H linear bound")
    require(F(16, 45) + c * c / (1 - c / 16) < 1, "log(2 - U(z)) quadratic bound")
    require(F(16, 15) + F(16, 25) + 1 < 3, "sum of quadratic z^2 bounds")
    require(F(3, 2) + F(11, 8) == F(23, 8), "linear constant 23/8")
    require(F(6, 1) / F(8, 3) + 2 == F(17, 4), "linear a coefficient 17/4")
    coeff_m2 = 48 + (F(17, 4) ** 2 + 16) / 2
    require(coeff_m2 == F(2081, 32), "m^-2 numerator 2081/32")
    require(F(9, 8) - coeff_m2 / 64 == F(223, 2048), "exact m >= 64 margin 223/2048")
    require(F(223, 2048) > F(1, 10), "m >= 64 margin > 1/10")
    print("PASS [1/4]: All analytic tail constants (m >= 64) verified in exact rationals.")


def check_box_grid():
    """Primary certificate for 3 <= m <= 63: 307,684 exact rational boxes."""
    intervals = [(F(3, 8), F(368, 1000))]
    for k in range(15, 40):
        t = F(k, 40)
        f = t * neg_log_upper(t)
        intervals.append((F(k + 1, 40), ceil_grid(f, 10**8)))
    require(len(intervals) == 26, len(intervals))

    count = 0
    worst = F(0)
    where = None
    for m in range(3, 64):
        target = 1 - F(1, 20 * m)
        for j in range(194):
            a = 1 + F(j, 500)
            z = min(F(1, 2), exp_upper((a + F(1, 500)) * (m - 2) / m) / m)
            h = H(z)
            factor = (m - 2) * (2 - a) * z * K(h) / (2 - U(z))
            for b, f in intervals:
                value = factor * f * H(z * b)
                if value > worst:
                    worst, where = value, (m, j, b)
                require(value < target, ("box failure", m, j, b, value, target))
                count += 1
    require(count == 307684, count)
    require(worst < F(986191, 10**6), worst)
    print(
        f"PASS [2/4]: {count} rational boxes for 3 <= m <= 63. "
        f"Worst upper bound < {ceil_grid(worst, 10**6)} at (m, j, b+) = {where}."
    )


def taylor_poly(x, degree):
    value = F(1)
    for k in range(degree, 0, -1):
        value = 1 + value * x / k
    return value


def check_grid_free():
    """Independent certificate for 3 <= m <= 63: 3,050 intervals in (m, A), no t-grid.

    For z in (0, 1/2], f_z(t) = t log(1/t) H(zt) satisfies (with x = zt, y(x) = (1-x)(1-x/2)):
      (1 - x)^3 f_z'(t) = log(1/t) - y(x),
    whose derivative is -1/t + z(3/2 - x) <= -1/4 < 0. At the unique maximizer t* in (0, 1),
    f_z(t*) = t* (1 + x*^2 / (4(1 - x*))), which increases with t*.
    If t * Taylor_8(y(zt)) >= 1, then t * exp(y(zt)) >= 1, so t >= t*.
    For exp(r), Taylor_13(-r) <= exp(-r) by alternating Taylor remainder; positivity is checked.
    """
    require(taylor_poly(F(7, 5), 6) > 4, "log(4) < 7/5")
    count = 0
    worst = F(0)
    least_slack = F(1)
    worst_at = least_at = None
    for m in range(3, 64):
        target = 1 - F(1, 20 * m)
        for j in range(50):
            a = 1 + F(j, 125)
            r = (a + F(1, 125)) * (m - 2) / m
            lower_exp_neg = taylor_poly(-r, 13)
            require(lower_exp_neg > 0, ("nonpositive exp(-r) bound", m, a))
            z = min(F(1, 2), F(ceil(10**7 / (m * lower_exp_neg)), 10**7))
            # Bisect an exact upper bound hi >= t*.
            lo, hi = F(0), F(1)
            for _ in range(15):
                mid = (lo + hi) / 2
                xm = z * mid
                if mid * taylor_poly((1 - xm) * (1 - xm / 2), 8) >= 1:
                    hi = mid
                else:
                    lo = mid
            xh = z * hi
            peak = hi * (1 + xh * xh / (4 * (1 - xh)))
            h = H(z)
            denom = 2 - U(z)
            require(0 < z <= F(1, 2) and h >= 1 and denom > 0, (m, a))
            upper = (m - 2) * (2 - a) * z * peak * K(h) / denom
            slack = target - upper
            require(slack > 0, ("grid-free failure", m, a, upper, target))
            if upper > worst:
                worst, worst_at = upper, (m, a)
            if slack < least_slack:
                least_slack, least_at = slack, (m, a)
            count += 1
    require(count == 3050, count)
    require(least_slack > F(8514, 10**6), least_slack)
    print(
        f"PASS [3/4]: {count} grid-free (m, A) intervals for 3 <= m <= 63. "
        f"Least slack >= {F(int(least_slack * 10**9), 10**9)} at (m, A_left) = {least_at}."
    )


def check_small_tree_sanity():
    """Exact rational enumeration sanity checks on P_11 (q=3, Delta=2) and Corollary 2."""
    # Exact DP on path v_0 - v_1 - ... - v_D with q = 3 (Delta = 2, sharp threshold q = Delta + 1).
    for D in (1, 2, 3, 5, 10):
        dp0 = [1, 0, 0]
        dp1 = [0, 1, 0]
        for _ in range(D):
            s0, s1 = sum(dp0), sum(dp1)
            dp0 = [s0 - x for x in dp0]
            dp1 = [s1 - x for x in dp1]
        p0 = [F(x, sum(dp0)) for x in dp0]
        p1 = [F(x, sum(dp1)) for x in dp1]
        tv = sum(abs(x - y) for x, y in zip(p0, p1)) / 2
        # Exact closed form on 3-colored path: TV = 2^(-D).
        require(tv == F(1, 2**D), ("path TV identity", D, tv))
        # Compare TV^2 against (24 * Delta^2)^2 * (rho^2)^(D-3) for D >= 3.
        if D >= 3:
            rhs_sq = F(24 * 4) ** 2 * F(59, 60) ** (D - 3)
            require(tv * tv <= rhs_sq, ("Theorem 1 bound", D, tv))
    # Worked instance from Section 1 (d=1, m=3): r = (1/2, 1/2, 0), dr = (1, -1, 0).
    # Verify exact recursion outputs p = (1/4, 1/4, 1/2), dp = (-1/2, 1/2, 0).
    r = [F(1, 2), F(1, 2), F(0)]
    dr = [F(1), F(-1), F(0)]
    t = [1 - x for x in r]
    Z = sum(t)
    p = [x / Z for x in t]
    xi = [dx / (1 - x) for x, dx in zip(r, dr)]
    avg_xi = sum(pi * xii for pi, xii in zip(p, xi))
    dp = [pi * (avg_xi - xii) for pi, xii in zip(p, xi)]
    require(p == [F(1, 4), F(1, 4), F(1, 2)], p)
    require(dp == [F(-1, 2), F(1, 2), F(0)], dp)
    # Corollary 2 sharpness counterexample: decorated path v_0 - ... - v_n with 2 <= q <= 6.
    # Each vertex v_k has q-2 pendant leaves pinned to {2, ..., q-1}, leaving list {0, 1}.
    for q in range(2, 7):
        for n in range(1, 7):
            # Exact DP counting valid proper colorings of the decorated path from v_n to v_0.
            c0 = [1 if c == 0 else 0 for c in range(q)]
            c1 = [1 if c == 1 else 0 for c in range(q)]
            for _ in range(n):
                s0, s1 = sum(c0), sum(c1)
                c0 = [s0 - c0[c] if c < 2 else 0 for c in range(q)]
                c1 = [s1 - c1[c] if c < 2 else 0 for c in range(q)]
            require(sum(c0) == 1 and sum(c1) == 1, ("unique extension", q, n))
            tv = sum(abs(F(a) - F(b)) for a, b in zip(c0, c1)) / 2
            require(tv == F(1), ("sharpness TV == 1", q, n, tv))
    print(
        "PASS [4/4]: Exact path enumeration (q=3, Delta=2), Corollary 2 counterexample "
        "(q=2..6, n=1..6), and Section 1 worked instance verified."
    )


def main():
    check_tail_constants()
    check_box_grid()
    check_grid_free()
    check_small_tree_sanity()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
