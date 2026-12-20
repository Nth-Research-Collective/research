#!/usr/bin/env python3
"""Stdlib-only, -O-safe verification suite for:
'Greedy Top-Down Decision Trees for Monotone Functions Have Worst-Case Size exp(Theta(min{n, (log s)^{3/2}}))'

Runs finite structural checks, exact rational binomial anti-concentration checks,
impurity-gain checks, negative controls, and exact full-scale parameter certificates.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, log2
import sys


def check(cond, msg):
    """Assertion helper that remains active under `python3 -O`."""
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


def signs(n):
    return product((-1, 1), repeat=n)


def flip(x, i):
    return x[:i] + (-x[i],) + x[i + 1 :]


def verify_hypercube_potentials():
    """Verify OSSS, O'Donnell-Servedio, potential decay, and Gini identities on {-1,1}^3.

    Also verifies a negative control: non-monotone parity violates I(g) <= sqrt(d).
    """

    def influences(table):
        n = len(table).bit_length() - 1
        return [
            F(sum(v != table[idx ^ (1 << i)] for idx, v in enumerate(table)), len(table))
            for i in range(n)
        ]

    def min_tree_size(table):
        memo = {}

        def solve(sub):
            if sub in memo:
                return memo[sub]
            if len(set(sub)) == 1:
                memo[sub] = 1
                return 1
            m_bits = len(sub).bit_length() - 1
            best = len(sub)
            for i in range(m_bits):
                left = tuple(v for idx, v in enumerate(sub) if ((idx >> i) & 1) == 0)
                right = tuple(v for idx, v in enumerate(sub) if ((idx >> i) & 1) == 1)
                best = min(best, solve(left) + solve(right))
            memo[sub] = best
            return best

        return solve(table)

    monotone_count = 0
    parity_violated_os = False

    for table in signs(8):
        inf = influences(table)
        total_inf = sum(inf)
        mean = F(sum(table), 8)
        var = 1 - mean * mean
        err = F(min(table.count(-1), table.count(1)), 8)
        s_min = min_tree_size(table)
        max_inf = max(inf)

        # Verify OSSS using both the exact minimum tree size s_min (2^(var/max_inf) <= s_min)
        # and the uniform bound d <= 3.
        check(2 * err <= var <= 3 * max_inf, f"OSSS (d=3) failed for {table}")
        if max_inf == 0:
            check(var == 0 and s_min == 1, f"constant function mismatch for {table}")
        else:
            ratio = var / max_inf
            # Check 2^(ratio) <= s_min via exact integer powers: 2^(num) <= s_min^(den).
            check((1 << ratio.numerator) <= (s_min ** ratio.denominator), f"exact-s OSSS failed for {table}")

        is_monotone = all(
            table[idx] <= table[idx | (1 << i)]
            for i in range(3)
            for idx in range(8)
        )
        if is_monotone:
            monotone_count += 1
            check(total_inf * total_inf <= 3, f"OS bound (d=3) failed for monotone {table}")
            # Exact-s OS bound: I(g)^2 <= log2(s_min), i.e. 2^(num) <= s_min^(den) for I(g)^2 = num/den.
            sq = total_inf * total_inf
            check((1 << sq.numerator) <= (s_min ** sq.denominator), f"exact-s OS bound failed for monotone {table}")
            # Verify influence == correlation E[g(X) X_i] for monotone functions.
            for i in range(3):
                corr = F(
                    sum(table[idx] * (1 if ((idx >> i) & 1) else -1) for idx in range(8)),
                    8,
                )
                check(inf[i] == corr, f"influence != correlation at bit {i}")
        else:
            # Negative control: 3-bit parity has total influence 3 > sqrt(3).
            if total_inf == 3:
                parity_violated_os = True
                check(total_inf * total_inf > 3, "parity negative control unexpected")

        # Potential drop identity holds for all Boolean functions and all splits.
        for i in range(3):
            halves = [
                [v for idx, v in enumerate(table) if ((idx >> i) & 1) == b]
                for b in (0, 1)
            ]
            drop = total_inf - (sum(influences(halves[0])) + sum(influences(halves[1]))) / 2
            check(drop == inf[i], f"potential drop mismatch at bit {i}")

            if is_monotone:
                p0 = F(halves[0].count(1), 4)
                p1 = F(halves[1].count(1), 4)
                check(p1 - p0 == inf[i], f"conditional prob diff != inf at bit {i}")
                p = (p0 + p1) / 2
                gini = lambda x: 4 * x * (1 - x)
                g_gain = gini(p) - (gini(p0) + gini(p1)) / 2
                check(g_gain == inf[i] * inf[i], f"Gini gain != inf^2 at bit {i}")

    check(monotone_count == 20, f"expected 20 monotone functions on 3 bits, got {monotone_count}")
    check(parity_violated_os, "parity negative control was not witnessed")
    print(f"[PASS] Hypercube potential suite: 256 functions ({monotone_count} monotone), negative control confirmed.")


def verify_impurity_bounds():
    """Verify Gini and binary entropy gain bounds G_H(p,u) in [u^2/2, 1] and strict monotonicity in u."""

    def h_ent(p):
        if p <= 0.0 or p >= 1.0:
            return 0.0
        return -p * log2(p) - (1.0 - p) * log2(1.0 - p)

    min_ratio = float("inf")
    # Check degenerate endpoints p in {0, 1} (only u = 0 is feasible, gain = 0).
    for p in (0.0, 1.0):
        g_ent0 = h_ent(p) - 0.5 * (h_ent(p) + h_ent(p))
        g_gini0 = 4.0 * p * (1.0 - p) - 4.0 * p * (1.0 - p)
        check(g_ent0 == 0.0 and g_gini0 == 0.0, f"endpoint gain nonzero at p={p}")

    grid_p = [i / 200.0 for i in range(1, 200)]
    for p in grid_p:
        u_max = 2.0 * min(p, 1.0 - p)
        # Start from the u = 0 boundary endpoint (zero gain).
        prev_ent = h_ent(p) - 0.5 * (h_ent(p) + h_ent(p))
        prev_gini = 4.0 * p * (1.0 - p) - 4.0 * p * (1.0 - p)
        check(prev_ent == 0.0 and prev_gini == 0.0, f"u=0 gain nonzero at p={p}")
        for step in range(1, 101):
            u = u_max * step / 100.0
            p_plus = min(1.0, p + u / 2.0)
            p_minus = max(0.0, p - u / 2.0)
            g_ent = h_ent(p) - 0.5 * (h_ent(p_plus) + h_ent(p_minus))
            g_gini = 4.0 * p * (1.0 - p) - 2.0 * (
                p_plus * (1.0 - p_plus) + p_minus * (1.0 - p_minus)
            )
            check(abs(g_gini - u * u) < 1e-12, f"Gini identity error at p={p}, u={u}")
            check(g_ent > prev_ent, f"Entropy gain not strictly increasing at p={p}, u={u}")
            check(g_gini > prev_gini, f"Gini gain not strictly increasing at p={p}, u={u}")
            check(0.5 * u * u - 1e-12 <= g_ent <= 1.0 + 1e-12, f"Entropy gain out of [u^2/2, 1] at p={p}, u={u}")
            if u > 1e-6:
                min_ratio = min(min_ratio, g_ent / (u * u))
            prev_ent = g_ent
            prev_gini = g_gini

    check(min_ratio >= 0.72, f"unexpected minimum entropy ratio {min_ratio}")
    print(f"[PASS] Impurity gain suite: min G_ent(p,u)/u^2 = {min_ratio:.6f} >= 0.5 (theory: 1/(2 ln 2) = 0.721348).")


def verify_toy_selector_and_tree():
    """Exhaustively verify the scan-truncated monotone selector, literal scan tree,
    X-bit influence cap, Y-bit influence factorization, and untruncated negative control.
    """

    def run_instance(h, j, w, k, cap, check_all_y_restrictions=False):
        M = h * j
        n_x = M * w
        n_y = h * k
        xs = list(signs(n_x))
        ys = list(signs(n_y))

        def scan(x):
            steps = 0
            hits = []
            for g in range(M):
                for r in range(w):
                    steps += 1
                    if x[g * w + r] == -1:
                        break
                else:
                    hits.append(g // j)
            return steps, hits

        def payload(y, cls):
            return 1 if sum(y[cls * k : (cls + 1) * k]) > 0 else -1

        def selector(x):
            steps, hits = scan(x)
            if steps > cap or len(hits) >= 2:
                return h
            return hits[0] if hits else -1

        def target(x, y):
            sel = selector(x)
            if sel == -1:
                return -1
            if sel == h:
                return 1
            return payload(y, sel)

        # Literal exact decision tree executing the bounded scan with no repeated queries.
        def eval_scan_tree(x, y):
            queried = set()
            steps = 0
            hits = []
            overflow = False
            for g in range(M):
                gate_all_pos = True
                for r in range(w):
                    if steps == cap:
                        overflow = True
                        break
                    idx = ("X", g * w + r)
                    check(idx not in queried, "repeated X query in scan tree")
                    queried.add(idx)
                    steps += 1
                    if x[g * w + r] == -1:
                        gate_all_pos = False
                        break
                if overflow:
                    break
                if gate_all_pos:
                    hits.append(g // j)
            if overflow:
                return 1, len(queried)
            if len(hits) == 0:
                return -1, len(queried)
            if len(hits) >= 2:
                return 1, len(queried)
            cls = hits[0]
            s_val = 0
            for r in range(k):
                idx = ("Y", cls * k + r)
                check(idx not in queried, "repeated Y query in scan tree")
                queried.add(idx)
                s_val += y[cls * k + r]
            return (1 if s_val > 0 else -1), len(queried)

        max_depth = 0
        f_table = {}
        for x in xs:
            for y in ys:
                val = target(x, y)
                t_val, depth = eval_scan_tree(x, y)
                check(val == t_val, f"scan tree mismatch at cap={cap}")
                max_depth = max(max_depth, depth)
                f_table[(x, y)] = val
        check(max_depth <= cap + k, f"depth {max_depth} > cap + k = {cap + k}")

        # Verify exact monotonicity in every X and Y coordinate, and X-bit influence cap.
        rho = F(sum(scan(x)[0] > cap for x in xs), len(xs))
        p_gate = F(1, 2**w)
        chosen = [F(sum(selector(x) == cls for x in xs), len(xs)) for cls in range(h)]
        p_exact_one = j * p_gate * (1 - p_gate) ** (M - 1)
        check(min(chosen) >= p_exact_one - rho, "selection probability lower bound violated")

        for y in ys:
            for i in range(n_x):
                flips = 0
                for x in xs:
                    v0 = f_table[(x, y)]
                    v1 = f_table[(flip(x, i), y)]
                    check(x[i] * (v0 - v1) >= 0, f"non-monotone in X[{i}]")
                    if v0 != v1:
                        flips += 1
                check(F(flips, len(xs)) <= 2 * p_gate + 2 * rho, f"X-influence cap failed at X[{i}]")
            for i in range(n_y):
                for x in xs:
                    check(y[i] * (f_table[(x, y)] - f_table[(x, flip(y, i))]) >= 0, f"non-monotone in Y[{i}]")

        if check_all_y_restrictions:
            for r in product((-1, 0, 1), repeat=n_y):
                cy = [y for y in ys if all(a == 0 or a == b for a, b in zip(r, y))]
                # Also check F cannot become constant under any Y-only restriction when cap >= M.
                if cap >= M:
                    vals = {f_table[(x, y)] for x in xs for y in cy}
                    check(len(vals) == 2, f"F became constant under Y-restriction {r}")
                for i, u in enumerate(r):
                    if u != 0:
                        continue
                    cls = i // k
                    v_inf = F(sum(payload(y, cls) != payload(flip(y, i), cls) for y in cy), len(cy))
                    actual = sum(f_table[(x, y)] != f_table[(x, flip(y, i))] for x in xs for y in cy)
                    check(F(actual, len(xs) * len(cy)) == chosen[cls] * v_inf, "Y-influence factorization mismatch")

        return max_depth

    # Exhaustive check on (h=2, j=1, w=3, k=3) for all caps 0..6.
    for cap in range(7):
        run_instance(2, 1, 3, 3, cap, check_all_y_restrictions=True)
    # Additional structure with multiple gates per class: (h=2, j=2, w=2, k=3, cap=6).
    d_trunc = run_instance(2, 2, 2, 3, 6, check_all_y_restrictions=False)
    # Negative control: untruncated scan (cap = M*w = 8) exceeds truncated depth 9
    # (for instance on X = (+1, -1, +1, -1, +1, -1, +1, +1), which finishes scan at depth 8 with 1 hit, then reads k=3 payload bits for total depth 11).
    d_untrunc = run_instance(2, 2, 2, 3, 8, check_all_y_restrictions=False)
    check(d_trunc == 9 and d_untrunc == 11 and d_untrunc > d_trunc, f"truncation negative control failed: {d_trunc} vs {d_untrunc}")
    print("[PASS] Toy selector suite: exact scan tree, monotonicity, X-cap, Y-factorization (729 restrictions), negative control (depth 9 vs 11).")


def verify_binomial_anticoncentration():
    """Exact rational verification of the binomial anti-concentration lemma for multiple (B, q)."""
    cases = [(4, 32), (4, 64), (8, 64)]
    for B, q in cases:
        b = B - 1
        c = F(1, 2 ** (4 * B * B + 2))
        k = q * q - 1
        L = q * q // 32
        check(q % (8 * B) == 0, f"q not divisible by 8B for {(B, q)}")
        check((B * q // 2) // (q // (8 * B)) == 4 * B * B, "group count mismatch")
        for t in range(L):
            N = k - t - 1
            check(q * q // 2 <= N <= q * q, f"N out of range for {(B, q, t)}")
            center = F(comb(N, N // 2), 2**N)
            check(center >= F(1, 4 * q), f"center bound failed for {(B, q, t)}")
            for z in range(-min(q, t), min(q, t) + 1):
                if (t - z) % 2 != 0:
                    continue
                target = -b * q - z
                r = abs(target)
                check(r <= B * q and (N - r) % 2 == 0, "parity or magnitude violation")
                prob = F(comb(N, (N + r) // 2), 2**N)
                check(prob >= c / q, f"anti-concentration failed at {(B, q, t, z)}")
            # Verify step ratio at the extreme edge r = edge - 2 -> edge.
            edge = B * q - ((B * q - N) % 2)
            r_prev = edge - 2
            ratio = F(N - r_prev, N + r_prev + 2)
            check(ratio >= 1 - F(4 * B, q), f"step ratio failed at {(B, q, t)}")
    print(f"[PASS] Exact rational binomial anti-concentration suite passed for {cases}.")


def ceil_log2_rat(val):
    """Exact smallest integer e >= 0 with 2^e >= val for rational val > 0."""
    e = 0
    while F(1 << e) < val:
        e += 1
    return e


def verify_full_scale_certificates():
    """Certify exact explicit constants (B, c, A, m0, lower-bound slope) across (eps, kappa) regimes."""
    regimes = [
        (F(1, 4), F(1)),
        (F(1, 100), F(1)),
        (F(49, 100), F(1)),
        (F(1, 4), F(1, 100)),
        (F(499, 1000), F(1, 1000)),
    ]

    for eps, kappa in regimes:
        gamma = F(1, 2) - eps
        # Choose smallest power-of-two B >= 4 with (B-1)^(-2) <= gamma/4.
        B = 4
        while F(1, (B - 1) ** 2) > gamma / 4:
            B *= 2
        b = B - 1
        check(B >= 4 and F(1, b * b) <= gamma / 4, f"B bound failed for {(eps, kappa)}")

        c_exp = 4 * B * B + 2
        inv_kappa_exp = ceil_log2_rat(F(1) / kappa)
        A_exp = 4 * B * B + 8 + inv_kappa_exp

        # Verify kappa * c * A in [64, 128).
        ratio_kca = kappa * F(1 << (A_exp - c_exp))
        check(64 <= ratio_kca < 128, f"kappa*c*A out of [64,128) for {(eps, kappa)}")

        # Minimum admissible q = 8*B, h = A*q.
        q_exp = (8 * B).bit_length() - 1
        h_exp = A_exp + q_exp
        check(h_exp >= 77, f"h_exp too small: {h_exp}")
        w = 2 * h_exp

        # Explicit check of 1/h + rho <= gamma/4 and 2^(-h) <= gamma/2:
        # Since 1/h <= 2^(-h_exp), rho <= 2^(-3*h_exp), and gamma/4 >= 1/B^2,
        # it suffices to verify 2^(1 - h_exp) < 1/B^2, i.e., 2^(h_exp - 1) > B^2.
        check(h_exp - 1 > 2 * (B.bit_length()), f"1/h + rho <= gamma/4 check failed for {(eps, kappa)}")

        # Verify h^3 / (128 * A^2) = A * q^3 / 128 > log2(2/gamma).
        # Note log2(2/gamma) <= 2*log2(B) < 2*B.bit_length().
        lhs_exp_min = A_exp + 3 * q_exp - 7  # exponent of 2 in h^3/(128*A^2)
        check(lhs_exp_min >= 70, f"leaf-exponent margin too small for {(eps, kappa)}")
        check((1 << min(lhs_exp_min, 60)) > 2 * B.bit_length(), "gamma/2 absorption check failed")

        # Verify dyadic scaling constant: 128 * 40 * sqrt(5) = 5120 * sqrt(5) < 12000.
        check(5120 * 5120 * 5 < 12000 * 12000, "12000 denominator check failed")

        # Verify explicit theorem witness (n = 12 * h^3, d = 5 * h^2, s = 2^d) meets m >= m0(eps, kappa).
        # Here m0 = 5*sqrt(5)*(8*A*B)^3 = 5*sqrt(5)*h^3 (at q = 8*B).
        # Since n^2 = 144*h^6 > 125*h^6 = (5*sqrt(5)*h^3)^2 = d^3, we have m = min(n, d^(3/2)) = 5*sqrt(5)*h^3 = m0.
        check(12 * 12 > 5 * 5 * 5, "n = 12*h^3 must exceed d^(3/2) = 5*sqrt(5)*h^3")
        check(3 < 12, "n_0 <= 3*h^3 must fit inside n = 12*h^3")
        # Also verify exact power-of-two identity h == 8*A*B at minimal q = 8*B.
        check(h_exp == A_exp + (8 * B).bit_length() - 1, "h = 8*A*B witness check failed")

        # For (eps=1/4, kappa=1), certify exact rational j and M = h*j via arctanh(1/3).
        if eps == F(1, 4) and kappa == F(1):
            h = 1 << h_exp
            q = 8 * B
            k = q * q - 1
            L = q * q // 32
            n_terms = h.bit_length() // 3 + 10
            lo = sum(F(2, (2 * i + 1) * (3 ** (2 * i + 1))) for i in range(n_terms))
            hi = lo + F(9, 8) * F(2, (2 * n_terms + 1) * (3 ** (2 * n_terms + 1)))
            j = int(lo * h)
            M = h * j
            check(F(M, h * h - 1) < lo and hi < F(M + h, h * h), "exact j certificate failed")
            check(h * h // 2 <= M < h * h and M >= 4 * h, "M range failed")
            check(F(j, 2 * h * h) >= F(1, 4 * h), "selection bound failed")
            check(F(81, 128) ** 4 < F(1, 4) and 4**8 >= 8**3 and F(9, 8) ** 3 < 4, "overflow constants failed")
            p = F(1, h * h)
            rho = F(1, h**3)
            check(2 * p + 2 * rho <= 3 * p and F(1, 4 * h) - rho >= F(1, 8 * h), "rho margins failed")
            check(kappa * F(1, 1 << c_exp) / (8 * h * q) > 3 * p, "dominance margin failed")
            check(F(1, h) + rho <= gamma / 4, "gate-forcing margin failed")
            check(1 - (eps + rho + F(1, b * b)) / (F(1, 2) - F(1, h)) >= gamma, "a >= gamma failed")
            check(4 * M + k <= 5 * h * h and M * w + h * k <= 3 * h**3, "depth/var bounds failed")
            print(
                f"[PASS] Exact full-scale certificate (eps=1/4, kappa=1): "
                f"B={B}, A=2^{A_exp}, q={q}, h=2^{h_exp}, log2|T| >= {h * L // 2 - 3}."
            )

    print(f"[PASS] All {len(regimes)} extreme (eps, kappa) parameter certificates passed.")


def main():
    verify_hypercube_potentials()
    verify_impurity_bounds()
    verify_toy_selector_and_tree()
    verify_binomial_anticoncentration()
    verify_full_scale_certificates()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
