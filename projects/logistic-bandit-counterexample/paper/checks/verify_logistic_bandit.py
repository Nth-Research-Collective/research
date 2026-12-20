#!/usr/bin/env python3
"""Exact standard-library verifier for:
'A Finite Logistic Bandit Refutes a Published Information-Ratio Bound
and Fixes the Exact Slope Exponents'.

Every check uses exact integer and rational arithmetic (fractions.Fraction)
with Python 3 standard library only and zero floating-point arithmetic.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def check_euler_bounds():
    """Verify exact rational bounds 2 < 271/100 < e < 272/100 < 11/4."""
    e_lo = sum(Q(1, factorial(j)) for j in range(6))
    e_hi = e_lo + Q(1, factorial(6)) * Q(6, 5)
    assert Q(2) < Q(271, 100) < e_lo < e_hi < Q(272, 100) < Q(11, 4)
    e_hi_simple = sum(Q(1, factorial(j)) for j in range(4)) + Q(5, 4 * 24)
    assert Q(2) < e_lo < e_hi < e_hi_simple < Q(11, 4)
    return e_lo, e_hi


def round_out(lo, hi, scale=10 ** 40):
    """Exact outward rational rounding: returned (r_lo, r_hi) satisfies r_lo <= lo <= hi <= r_hi."""
    r_lo = Q((lo.numerator * scale) // lo.denominator, scale)
    r_hi = Q((hi.numerator * scale + hi.denominator - 1) // hi.denominator, scale)
    assert r_lo <= lo <= hi <= r_hi
    return r_lo, r_hi


def exp_interval(x, steps=20):
    """Exact rational enclosure (lo, hi) for exp(x), x in Q, using scaling & squaring.

    For 0 <= y <= 1/2, exp(y) = sum_{k=0}^{steps-1} y^k/k! + R, with 0 <= R <= 2*y^steps/steps!.
    Outward rounding after each squaring keeps denominators bounded while preserving rigor.
    """
    x = Q(x)
    if x < 0:
        lo, hi = exp_interval(-x, steps)
        return round_out(Q(1) / hi, Q(1) / lo)
    s = 0
    y = x
    while y > Q(1, 2):
        y /= 2
        s += 1
    partial = Q(0)
    term = Q(1)
    for k in range(steps):
        if k > 0:
            term = term * y / k
        partial += term
    rem = (term * y / steps) * 2
    lo, hi = round_out(partial, partial + rem)
    for _ in range(s):
        lo, hi = round_out(lo * lo, hi * hi)
    assert 0 < lo <= hi
    return lo, hi


def sigma_interval(z, steps=20):
    """Exact rational enclosure (lo, hi) for sigma(z) = 1 / (1 + exp(-z))."""
    elo, ehi = exp_interval(-Q(z), steps)
    return round_out(Q(1) / (1 + ehi), Q(1) / (1 + elo))


def verify_signed_cube_shell_sum(m, beta, s, T, target_bits, e_lo, e_hi):
    """Exact rational verification of the signed-cube witness over all m+1 shells."""
    g = (Q(1) + s) / 2
    h = (Q(1) - s) / 2
    assert g + h == 1 and g - h == s and g > 0 and h > 0

    top = beta * s
    step = 2 * beta * g / m
    assert top.denominator == 1 and step > 0
    top_int = int(top)

    first = (e_hi if top_int >= 0 else e_lo) ** top_int
    a, b = (Q(1) / (1 + step)).as_integer_ratio()

    term = b ** m
    total = term
    count = 1
    mass = 1
    for j in range(1, m + 1):
        term, rem = divmod(term * a * (m + 1 - j), b * j)
        assert rem == 0
        count, rem = divmod(count * (m + 1 - j), j)
        assert rem == 0
        if j in (1, m // 2, m):
            assert count == comb(m, j)
        mass += count
        total += term

    assert total == (a + b) ** m and mass == 2 ** m
    q_upper = first * Q(total, (2 * b) ** m)
    assert q_upper < Q(1, 2 ** target_bits)

    p_star_lower = Q(1, 2) * (e_hi ** min(0, top_int))
    regret_lower = T * (p_star_lower * (1 - T * q_upper) - q_upper)
    assert 1 - T * q_upper > 0
    assert regret_lower > T * p_star_lower / 2
    return q_upper, p_star_lower, regret_lower


def verify_main_counterexample(e_lo, e_hi):
    """Verify Theorem 1: d = 4097, beta = 512, s = alpha = 1/4, T = 2^160."""
    m = 4096
    d = m + 1
    beta = 512
    s = Q(1, 4)
    T = 2 ** 160
    g = (Q(1) + s) / 2
    h = (Q(1) - s) / 2

    q_upper, p_lower, br_lower = verify_signed_cube_shell_sum(
        m, beta, s, T, 179, e_lo, e_hi
    )

    assert -h * beta == -192
    assert g ** 2 * beta ** 2 / (2 * m) == Q(25, 2)
    assert -h * beta + g ** 2 * beta ** 2 / (2 * m) == Q(-359, 2) < -179
    assert e_lo > 2

    r1_lower = p_lower - q_upper
    assert r1_lower > Q(1, 4)
    I1_upper = Q(180, 2 ** 179)
    gamma1_lower = (Q(1, 4) ** 2) / I1_upper
    assert gamma1_lower == Q(2 ** 179, 2880)

    tmlr_prop4 = 16 * d / (s ** 2)
    assert tmlr_prop4 == 1048832
    arxiv_prop3 = Q(9, 2) * d / (s ** 2)
    assert arxiv_prop3 == 294984
    dvr_conj1 = Q(d, 2)
    assert gamma1_lower > (2 ** 146) * tmlr_prop4
    assert tmlr_prop4 > arxiv_prop3 > dvr_conj1
    # Existential reading of Dong-Van Roy (2018) Proposition 2 for any epsilon <= 1/8:
    assert Q(2 ** 179, 11520) == (Q(1, 8) ** 2) / I1_upper
    assert Q(2 ** 179, 11520) > dvr_conj1

    assert br_lower > Q(T, 4)
    # Exact intermediate steps in Proof of Theorem 1 Part (c):
    prefactor = 4 * d / s
    assert prefactor == 65552
    assert 9 * prefactor == 589968 < 2 ** 20
    assert Q(beta * T, 2 * d) < 2 ** 156
    assert 3 + 6 * (2 ** 78) < 2 ** 81
    assert 2 * beta * T >= d
    draft_thm5_sq_upper = prefactor ** 2 * T * 81  # author-hosted copy: beta inside the inner root
    assert br_lower ** 2 > (2 ** 116) * draft_thm5_sq_upper
    # Journal (TMLR 02/2026) Theorem 5: (4d/alpha) sqrt(T log(3 + 6 beta sqrt(T/(2d)))).
    assert 10 * prefactor == 655520 < 2 ** 20
    assert 2 * d > 2 ** 13 and Q(T, 2 * d) < 2 ** 148  # so sqrt(T/(2d)) < 2^74
    assert 3 + 6 * beta * 2 ** 74 < 2 ** 86  # natural log below 86 < 100
    tmlr_thm5_sq_upper = prefactor ** 2 * T * 86
    assert br_lower ** 2 > (2 ** 116) * tmlr_thm5_sq_upper
    assert 3 + Q(6 * beta * T, d) < 2 ** 164
    assert br_lower ** 2 > (100 * d / s) ** 2 * T * 164

    print(
        f"PASS Theorem 1 witness (d={d}, beta={beta}, s={s}, T=2^160): "
        f"q < 2^-179, Gamma_1 > 2^179/2880 > 2^146 * (16d/alpha^2), "
        f"BR_T > T/4 > 2^58 * (TMLR Thm 5 RHS)"
    )


def verify_all_negative_witness(e_lo, e_hi):
    """Verify explicit all-negative witness: d = 4097, beta = 512, s = -1/8, T = 2^250."""
    m = 4096
    beta = 512
    s = Q(-1, 8)
    T = 2 ** 250
    _, _, br_lower = verify_signed_cube_shell_sum(m, beta, s, T, 260, e_lo, e_hi)
    assert br_lower ** 2 > (2 ** 40) * T
    print("PASS All-negative witness (d=4097, beta=512, s=-1/8, T=2^250): q < 2^-260, BR_T/sqrt(T) > 2^20")


def verify_small_worked_example():
    """Verify the m = 4, d = 5, s = 1/4 worked example table in Section 3."""
    m = 4
    s = Q(1, 4)
    g, h = (Q(1) + s) / 2, (Q(1) - s) / 2
    assert g == Q(5, 8) and h == Q(3, 8)
    expected_scores = [Q(1, 4), Q(-1, 16), Q(-3, 8), Q(-11, 16), Q(-1)]
    expected_counts = [1, 4, 6, 4, 1]
    for l in range(m + 1):
        score = s - 2 * g * l / m
        assert score == expected_scores[l]
        assert comb(m, l) == expected_counts[l]
    assert sum(expected_counts) == 2 ** m
    print("PASS Small worked example (m=4, d=5, s=1/4): all 5 Hamming shells verified")


def verify_explicit_constants(e_lo, e_hi):
    """Verify all explicit rational proof constants in Theorems 2 and 3 and Lemmas 4-10."""
    # Theorem 2 upper bound constant C_0 = 150:
    assert 32 * (e_hi ** 3) < 26 ** 2
    assert (18 ** 4) * 4 * (e_hi ** 7) < 147 ** 4
    assert 26 ** 2 + 147 ** 2 < 150 ** 2

    # Lemma 9 (Cellwise bound) constant C_cell = 72:
    assert (8 ** 4) * (e_hi ** 3) < 18 ** 4
    assert 1 + e_hi < 4
    assert e_hi < Q(4, 3) ** 8
    A2_upper = 2 * Q(4, 3) * (Q(131, 3) ** 2)
    assert A2_upper > 16
    assert 18 + A2_upper < 72 ** 2

    # Lemma 10 (Convex packing) eta-constants:
    eta = Q(1, 1024)
    b = 1 + eta
    assert 2 * eta / (1 - eta) < Q(1, 16)
    assert b * b - 1 + 2 * b * b * eta < Q(1, 16)
    assert (b ** 3) * (Q(1, 128) + 2 * eta) + eta < Q(1, 16)
    assert 1 - Q(2, 16) - Q(1, 128) > Q(1, 2)
    assert 1 + Q(1, 128) < 2

    # Theorem 2 and Theorem 3 lower bound constants:
    assert (16 ** 2) * 2 < 32 ** 2
    assert Q(1, 2) * (1 - Q(1, 8)) - Q(1, 8) > Q(1, 4)
    assert Q(1, 4) * (1 - Q(1, 8)) - Q(1, 16) > Q(1, 8)

    # Exponent profile b(s) = (1-s)/4 + min(s,0):
    for s in [Q(-1), Q(-1, 2), Q(-1, 3), Q(-1, 8), Q(0), Q(1, 4), Q(1)]:
        bs = (1 - s) / 4 + min(s, 0)
        assert bs == ((1 + 3 * s) / 4 if s <= 0 else (1 - s) / 4)
        assert bs <= Q(1, 4)
        assert (bs > 0) == (Q(-1, 3) < s < Q(1))

    # Termwise cosh bound (2k)! >= 2^k k! and algebraic identities:
    for k in range(65):
        assert factorial(2 * k) >= (2 ** k) * factorial(k)
    for m_small in range(1, 10):
        a_t, b_t = 5, 11
        lhs = sum(a_t ** sum(x) * b_t ** (m_small - sum(x)) for x in product((0, 1), repeat=m_small))
        assert lhs == (a_t + b_t) ** m_small
    for t, u, g_v, h_v in product(range(-2, 3), repeat=4):
        assert (t + g_v - u - h_v) ** 2 == (t - u) ** 2 + (g_v - h_v) ** 2 + 2 * (g_v - h_v) * (t - u)

    print("PASS All explicit constants (C_0=150, C_cell=72, packing constants, slope branches)")


def verify_tmlr_appendix_c_exact():
    """Exact rational interval certificate for the TMLR 2026 Appendix C variance-ratio failure.

    Evaluates R_64 = Var(Delta_bar) / Var(Delta) at m = 64, d = 65, beta = 64, alpha = 1/4
    using exact rational enclosures only (zero floating-point arithmetic).
    """
    m = 64
    beta = 64
    alpha = Q(1, 4)
    g = (Q(1) + alpha) / 2  # 5/8

    phi_a_lo, phi_a_hi = sigma_interval(beta * alpha)

    # First-order condition for delta_beta = argmax_{x > 0} Delta_beta(x, alpha)/x:
    # N(x) := phi_beta(alpha) - phi_beta(alpha - x) - x * beta * phi_beta(alpha - x) * (1 - phi_beta(alpha - x)).
    # By Gouverneur et al. Remark 28 (p. 23), N(x) is strictly increasing for x >= alpha = 1/4
    # and vanishes uniquely at x = delta_beta > 1/4.
    def N_interval(x):
        s_lo, s_hi = sigma_interval(beta * (alpha - x))
        # phi'(alpha - x) = beta * s * (1 - s); since x > 1/4, alpha - x < 0, so s < 1/2
        # and s*(1-s) is strictly increasing in s on (0, 1/2).
        assert s_hi < Q(1, 2)
        dp_lo = beta * s_lo * (1 - s_lo)
        dp_hi = beta * s_hi * (1 - s_hi)
        n_lo = phi_a_lo - s_hi - x * dp_hi
        n_hi = phi_a_hi - s_lo - x * dp_lo
        return n_lo, n_hi

    # Bracket delta_64 in (d_lo, d_hi) with width 10^-10 via sign change of N(x):
    d_lo = Q(2950609539, 10000000000)
    d_hi = Q(2950609540, 10000000000)
    assert alpha < d_lo < d_hi
    _, n_at_lo_hi = N_interval(d_lo)
    n_at_hi_lo, _ = N_interval(d_hi)
    assert n_at_lo_hi < 0 and n_at_hi_lo > 0

    # Because kappa_beta = max_{x>0} Delta(x)/x is achieved at delta_beta in (d_lo, d_hi):
    # Lower bound on kappa_beta: Delta_lo(d_lo) / d_lo.
    # Upper bound on kappa_beta: by monotonicity of Delta(x) and 1/x on [d_lo, d_hi],
    # Delta(delta_beta)/delta_beta <= Delta_hi(d_hi) / d_lo.
    s_dlo_lo, s_dlo_hi = sigma_interval(beta * (alpha - d_lo))
    s_dhi_lo, s_dhi_hi = sigma_interval(beta * (alpha - d_hi))
    D_dlo_lo = phi_a_lo - s_dlo_hi
    D_dhi_hi = phi_a_hi - s_dhi_lo
    kappa_lo = D_dlo_lo / d_lo
    kappa_hi = D_dhi_hi / d_lo
    assert 0 < kappa_lo < kappa_hi

    # Note: for x_l = 2*g*l/m = 5*l/256:
    # l = 15 gives 75/256 = 0.29296875 < d_lo; l = 16 gives 80/256 = 0.3125 > d_hi.
    # So EVERY shell l <= 15 is strictly below delta_64 and EVERY shell l >= 16 is strictly above delta_64!
    assert Q(5 * 15, 256) < d_lo and Q(5 * 16, 256) > d_hi

    # For each shell l = 0..m, compute exact rational intervals for s_l = sigma(beta*(alpha - x_l)).
    # Notice Delta(x_l) = phi_a - s_l, so Delta(x_j) - Delta(x_i) = s_i - s_j (phi_a cancels!).
    # Also for x > delta_beta: Delta_bar(x) = x * kappa_beta, so for i, j >= 16,
    # Delta_bar(x_j) - Delta_bar(x_i) = (x_j - x_i) * kappa_beta (exact, no interval dependency loss!).
    weights = [Q(comb(m, l), 2 ** m) for l in range(m + 1)]
    xs = [Q(5 * l, 256) for l in range(m + 1)]
    s_lo_list, s_hi_list = [], []
    Db_lo, Db_hi = [], []
    for l in range(m + 1):
        sl, sh = sigma_interval(beta * (alpha - xs[l]))
        s_lo_list.append(sl)
        s_hi_list.append(sh)
        if l == 0:
            Db_lo.append(Q(0))
            Db_hi.append(Q(0))
        elif l <= 15:
            Db_lo.append(phi_a_lo - sh)
            Db_hi.append(phi_a_hi - sl)
        else:
            Db_lo.append(xs[l] * kappa_lo)
            Db_hi.append(xs[l] * kappa_hi)

    def sq_interval(d_min, d_max):
        if d_min >= 0:
            return d_min * d_min, d_max * d_max
        if d_max <= 0:
            return d_max * d_max, d_min * d_min
        m_abs = max(-d_min, d_max)
        return Q(0), m_abs * m_abs

    var_D_lo, var_D_hi = Q(0), Q(0)
    var_Db_lo, var_Db_hi = Q(0), Q(0)
    for i in range(m + 1):
        wi = weights[i]
        for j in range(i + 1, m + 1):
            wij = wi * weights[j]
            # Delta(x_j) - Delta(x_i) = s_i - s_j > 0 since x_j > x_i.
            sq_lo, sq_hi = sq_interval(s_lo_list[i] - s_hi_list[j], s_hi_list[i] - s_lo_list[j])
            var_D_lo += wij * sq_lo
            var_D_hi += wij * sq_hi
            # Delta_bar(x_j) - Delta_bar(x_i):
            if i >= 16:
                dx = xs[j] - xs[i]
                var_Db_lo += wij * (dx * kappa_lo) ** 2
                var_Db_hi += wij * (dx * kappa_hi) ** 2
            elif j <= 15:
                var_Db_lo += wij * sq_lo
                var_Db_hi += wij * sq_hi
            else:
                b_lo, b_hi = sq_interval(Db_lo[j] - Db_hi[i], Db_hi[j] - Db_lo[i])
                var_Db_lo += wij * b_lo
                var_Db_hi += wij * b_hi

    assert var_D_lo > 0
    R_lo = var_Db_lo / var_D_hi
    R_hi = var_Db_hi / var_D_lo

    claimed = Q(16) / (alpha ** 2)  # 256
    assert Q(15609222, 100) < R_lo < R_hi < Q(15609223, 100)
    assert R_lo > 609 * claimed
    print(
        f"PASS TMLR Appendix C exact rational certificate (m=64, d=65, beta=64, alpha=1/4): "
        f"156092.22 < R_64 < 156092.23 (exceeds 16/alpha^2 = {claimed} by > 609x)"
    )


def verify_triplet_ratio_counterexample():
    """Exact rational verification of Section 3.3 item 1 (3-point containment ratio discrepancy).

    1. Verifies the exact quadratic-form identities V(F) = (8S - 4P)/27 and
       V_mix(F) = (43S - 8P)/243 across all 6 basis monomials of symmetric zero-diagonal
       matrices on 3 points via exact 27-triple enumeration.
    2. Brackets delta_64(1) in (1.0657467, 1.0657468) and certifies the strict ratio
       discrepancy on the ACTUAL beta = 64 logistic values of {(1,0), (-3/5,4/5), (-4/5,3/5)}
       under both Appendix B two-sided clipping (diff > 0.0167) and Appendix C upper-only clipping.
    """
    pts = [(Q(1), Q(0)), (Q(-3, 5), Q(4, 5)), (Q(-4, 5), Q(3, 5))]
    for x, y in pts:
        assert x * x + y * y == 1
    gaps = [[1 - (p[0] * q[0] + p[1] * q[1]) for q in pts] for p in pts]
    assert {gaps[0][1], gaps[0][2], gaps[1][2]} == {Q(8, 5), Q(9, 5), Q(1, 25)}

    def enum_V_and_Vmix_general(x1, x2, x3):
        F = [[Q(0), x1, x2], [x1, Q(0), x3], [x2, x3, Q(0)]]
        V = sum((F[i][j] - F[i][k]) ** 2 for i, j, k in product(range(3), repeat=3)) / 27
        V_mix = Q(0)
        for t0, t1, t2 in product(range(3), repeat=3):
            S_set = list({t0, t1, t2})
            nS = len(S_set)
            cond = sum((F[i][j] - F[i][k]) ** 2 for i, j, k in product(S_set, repeat=3)) / (nS ** 3)
            V_mix += cond / 27
        S = x1 * x1 + x2 * x2 + x3 * x3
        P = x1 * x2 + x1 * x3 + x2 * x3
        assert V == (8 * S - 4 * P) / 27
        assert V_mix == (43 * S - 8 * P) / 243
        return V, V_mix

    # Since V and V_mix are homogeneous quadratic forms in (x1, x2, x3), verifying on
    # the 6 independent points e1, e2, e3, e1+e2, e1+e3, e2+e3 proves the algebraic identity
    # identically for all (x1, x2, x3) in R^3!
    for vec in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]:
        enum_V_and_Vmix_general(Q(vec[0]), Q(vec[1]), Q(vec[2]))

    # Bracket delta_64(1) in (1.0657467, 1.0657468) via sign change of N_1(x):
    beta = 64
    phi1_lo, phi1_hi = sigma_interval(beta)

    def N1_interval(x):
        s_lo, s_hi = sigma_interval(beta * (1 - x))
        assert s_hi < Q(1, 2)
        dp_lo = beta * s_lo * (1 - s_lo)
        dp_hi = beta * s_hi * (1 - s_hi)
        return phi1_lo - s_hi - x * dp_hi, phi1_hi - s_lo - x * dp_lo

    d_lo = Q(10657467, 10000000)
    d_hi = Q(10657468, 10000000)
    assert Q(1) < d_lo < d_hi < Q(3, 2)
    _, n_at_lo_hi = N1_interval(d_lo)
    n_at_hi_lo, _ = N1_interval(d_hi)
    assert n_at_lo_hi < 0 and n_at_hi_lo > 0

    # Actual logistic enclosures for kappa_64(1), G_64 edges (a, b, 0),
    # Appendix B shifted denominator edges (c, c, 0), and Appendix C upper-clipped edges (c', c', t'):
    s_dlo_lo, s_dlo_hi = sigma_interval(beta * (1 - d_lo))
    s_dhi_lo, s_dhi_hi = sigma_interval(beta * (1 - d_hi))
    D_d_lo = phi1_lo - s_dlo_hi  # lower bound on Delta_64(delta_64)
    D_d_hi = phi1_hi - s_dhi_lo  # upper bound on Delta_64(delta_64)
    k_lo = D_d_lo / d_lo
    k_hi = D_d_hi / d_lo

    # G_64(x) = (x - delta_64) * kappa_64 for x >= delta_64, 0 otherwise:
    a_lo, a_hi = (Q(8, 5) - d_hi) * k_lo, (Q(8, 5) - d_lo) * k_hi
    b_lo, b_hi = (Q(9, 5) - d_hi) * k_lo, (Q(9, 5) - d_lo) * k_hi
    assert 0 < a_lo < a_hi < b_lo < b_hi

    # Appendix B two-sided clipped denominator (shifted by Delta_64(1) = phi_64(1) - 1/2):
    # At x = 8/5, 9/5 > delta_64 -> c = Delta_64(delta_64) - Delta_64(1) = 1/2 - phi_64(1 - delta_64).
    # At x = 1/25 < 1 -> 0.
    c_lo, c_hi = Q(1, 2) - s_dlo_hi, Q(1, 2) - s_dhi_lo
    assert 0 < c_lo < c_hi
    # Exact algebraic discrepancy 3*(b - a)^2 / (26 * c^2):
    diff_B_lo = Q(3, 26) * ((b_lo - a_hi) ** 2) / (c_hi * c_hi)
    diff_B_hi = Q(3, 26) * ((b_hi - a_lo) ** 2) / (c_lo * c_lo)
    assert Q(167, 10000) < diff_B_lo < diff_B_hi < Q(168, 10000)

    # Appendix C upper-only clipped denominator: edges (c', c', t') with c' = Delta_64(delta_64),
    # t' = Delta_64(1/25) = phi_64(1) - phi_64(24/25) > 0.
    s_t_lo, s_t_hi = sigma_interval(beta * Q(24, 25))
    t_lo, t_hi = phi1_lo - s_t_hi, phi1_hi - s_t_lo
    assert 0 < t_lo < t_hi < D_d_lo
    # For G: P_G / S_G = a*b / (a^2 + b^2) < 1/2 (strictly, since a < b).
    # For D_C: P_C / S_C = (c'^2 + 2 c' t') / (2 c'^2 + t'^2) > 1/2 iff 2 c' t' > t'^2 iff 2 c' > t' (TRUE!).
    assert 2 * D_d_lo > t_hi
    # Also compute exact rational lower bound on V(G)/V(D_C) - V_mix(G)/V_mix(D_C):
    # Using V/V_mix = 9*(8 - 4r)/(43 - 8r), which is strictly decreasing in r = P/S on [0, 1]!
    r_G_hi = (a_hi * b_hi) / (a_lo * a_lo + b_lo * b_lo)
    # Exact algebraic rearrangement: P_C/S_C = 1/2 + t'*(2*c' - t') / (2*(2*c'^2 + t'^2)) > 1/2:
    r_C_lo = Q(1, 2) + (t_lo * (2 * D_d_lo - t_hi)) / (2 * (2 * D_d_hi * D_d_hi + t_hi * t_hi))
    assert r_G_hi < Q(1, 2) < r_C_lo
    # Since f(r) = 9*(8 - 4r)/(43 - 8r) has f'(r) = -9*108/(43-8r)^2 < 0:
    f_G_lo = 9 * (8 - 4 * r_G_hi) / (43 - 8 * r_G_hi)
    f_C_hi = 9 * (8 - 4 * r_C_lo) / (43 - 8 * r_C_lo)
    assert f_G_lo > f_C_hi

    print(
        "PASS TMLR Appendix B/C triplet-ratio discrepancy (actual beta=64 logistic values): "
        "exact 6-basis quadratic identity, App.B diff in (0.0167, 0.0168), App.C P_G/S_G < 1/2 < P_C/S_C"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions execute.")
    e_lo, e_hi = check_euler_bounds()
    verify_main_counterexample(e_lo, e_hi)
    verify_all_negative_witness(e_lo, e_hi)
    verify_small_worked_example()
    verify_explicit_constants(e_lo, e_hi)
    verify_triplet_ratio_counterexample()
    verify_tmlr_appendix_c_exact()
    print("ALL CHECKS PASSED")
