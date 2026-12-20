"""Exact rational/integer stdlib verifier for:
Ordinary Thompson Sampling Has Bayesian Regret at Most 2d sqrt(T) in Linear Bandits
(Nth Research Collective).

Run with:
  python3 -I -B verify_thompson_linear.py
  python3 -I -B -O verify_thompson_linear.py

This script uses only the Python 3 standard library, explicit runtime checks
(active even under -O), and exact rational/integer arithmetic throughout (no
floating-point tolerances). It verifies concrete examples and discrete
calculations supporting the proofs; universal continuous and asymptotic
theorems are proved analytically in the accompanying manuscript.
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt


def check(cond, msg="verification check failed"):
    if not cond:
        raise RuntimeError(msg)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matsum(pairs):
    pairs = list(pairs)
    return tuple(
        tuple(sum(w * A[i][j] for w, A in pairs) for j in range(2))
        for i in range(2)
    )


def outer(a):
    return tuple(tuple(x * y for x in a) for y in a)


def add(A, B, c=1):
    return matsum(((1, A), (c, B)))


def mv(A, a):
    return tuple(dot(row, a) for row in A)


def trprod(A, B):
    return sum(A[i][j] * B[j][i] for i in range(2) for j in range(2))


def assert_psd_2x2(A):
    check(A[0][1] == A[1][0], "symmetry")
    check(min(A[0][0], A[1][1]) >= 0, "diag nonneg")
    check(A[0][0] * A[1][1] >= A[1][0] ** 2, "det nonneg")


def inv_2x2(A):
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    check(det != 0, "singular 2x2")
    return ((A[1][1] / det, -A[0][1] / det), (-A[1][0] / det, A[0][0] / det))


def rational_fourth_root_interval(x, scale=10**12):
    """Return exact rationals (lo, hi) with lo^4 <= x <= hi^4 for rational x > 0."""
    check(x > 0, "positive input for 4th root")
    # Compute integer r = floor((x * scale^4)^(1/4)) via two exact integer square roots.
    num = x.numerator * (scale**4)
    den = x.denominator
    s1 = isqrt(num // den)
    r = isqrt(s1)
    # Adjust r to exact floor of (num/den)^(1/4).
    while ((r + 1) ** 4) * den <= num:
        r += 1
    while (r**4) * den > num:
        r -= 1
    lo = F(r, scale)
    hi = F(r + 1, scale)
    check(lo**4 <= x <= hi**4, "4th root enclosure")
    return lo, hi


def root_fidelity_2x2_invariants(C, M):
    tr_cm = trprod(C, M)
    det_c = C[0][0] * C[1][1] - C[0][1] * C[1][0]
    det_m = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    check(det_c >= 0 and det_m >= 0, "psd determinants")
    return tr_cm, det_c * det_m


def check_worked_example():
    """Verify the anisotropic 2D worked example (Example 9) with exact rationals."""
    theta = [(F(1, 2), F(0)), (F(-1, 2), F(0)), (F(0), F(1)), (F(0), F(-1))]
    menu = [(F(1), F(0)), (F(-1), F(0)), (F(0), F(1, 2)), (F(0), F(-1, 2))]
    p0 = (F(1, 4), F(1, 4), F(1, 4), F(1, 4))
    best = [max(menu, key=lambda a: dot(a, t)) for t in theta]

    def moments(p):
        mu = tuple(sum(w * t[i] for w, t in zip(p, theta)) for i in range(2))
        C = add(matsum((w, outer(t)) for w, t in zip(p, theta)), outer(mu), -1)
        M = matsum((w, outer(a)) for w, a in zip(p, best))
        return mu, C, M

    mu1, C1, M1 = moments(p0)
    check(mu1 == (F(0), F(0)), "mu1")
    check(C1 == ((F(1, 8), F(0)), (F(0), F(1, 2))), "C1")
    check(M1 == ((F(1, 2), F(0)), (F(0), F(1, 8))), "M1")
    tr1, prod_det1 = root_fidelity_2x2_invariants(C1, M1)
    check(tr1 == F(1, 8) and prod_det1 == F(1, 256), "F1 invariants")
    Z_star = ((F(2), F(0)), (F(0), F(1, 2)))
    Z_inv = ((F(1, 2), F(0)), (F(0), F(2)))
    check(trprod(C1, Z_star) == F(1, 2) and trprod(M1, Z_inv) == F(1, 2), "Z_star")

    r1 = F(0)
    next_m = []
    outcomes = 0
    for a in menu:
        prob = sum(w for w, b in zip(p0, best) if b == a)
        r1 += prob * sum(w * (dot(t, b) - dot(t, a)) for w, t, b in zip(p0, theta, best))
        for y in (-1, 1):
            joint = [w * (1 + y * dot(t, a)) / 2 for w, t in zip(p0, theta)]
            mass = sum(joint)
            check(mass == F(1, 2), "conditional outcome mass")
            post = tuple(w / mass for w in joint)
            _, C2, M2 = moments(post)
            check(M2 == M1, "M2 == M1")
            next_m.append((prob * mass, M2))
            tr2, prod_det2 = root_fidelity_2x2_invariants(C2, M2)
            check(tr2 == F(15, 128) and prod_det2 == F(7, 2048), "F2 invariants")
            check(F(1, 16) + F(7, 128) == tr2, "F2 identity 1")
            check((F(1, 32) ** 2) * 14 == 4 * prod_det2, "F2 identity 2")
            check(16 * 14 < 15 * 15, "F2 < 31/64 exact rational")
            outcomes += 1
    check(r1 == F(1, 2), "r1 == 1/2")
    check(matsum(next_m) == M1, "martingale M")
    return outcomes


def check_tie_breaking_projection():
    """Verify Section 2 projection keeps original selector while projecting beta = P_S(theta)."""
    thetas = [(F(0), F(1)), (F(0), F(-1)), (F(1, 4), F(0))]
    p0 = (F(1, 4), F(1, 4), F(1, 2))
    best_a = [F(2), F(-1), F(2)]
    beta = [t[0] for t in thetas]

    def stats(p):
        mu = sum(w * b for w, b in zip(p, beta))
        C = sum(w * (b - mu) ** 2 for w, b in zip(p, beta))
        M = sum(w * (a**2) for w, a in zip(p, best_a))
        return mu, C, M

    _, C1, M1 = stats(p0)
    check(M1 == F(13, 4), "original selector M1 = 13/4")
    next_c, next_m, e_c2, r1 = F(0), F(0), F(0), F(0)
    for a in (F(-1), F(2)):
        prob = sum(w for w, b in zip(p0, best_a) if b == a)
        c = C1 * a
        e_c2 += prob * (c**2)
        r1 += prob * sum(w * (bt * ba - bt * a) for w, bt, ba in zip(p0, beta, best_a))
        for y in (-1, 1):
            joint = [w * (1 + y * a * bt) / 2 for w, bt in zip(p0, beta)]
            mass = sum(joint)
            post = tuple(w / mass for w in joint)
            _, C2, M2 = stats(post)
            next_c += prob * mass * C2
            next_m += prob * mass * M2
    check(next_m == M1, "tie-breaking martingale M")
    check(C1 - next_c >= e_c2, "tie-breaking cov drop")
    check(r1 >= 0 and r1**2 <= C1 * M1, "tie-breaking r1 <= F(C1, M1)")
    return M1


def check_posterior_tree():
    """Exact rational verification of posterior tree and Lemma 14 at q in {1/2, 3/4}."""
    theta = [(F(x, 4), F(y, 4)) for x, y in [(-1, 2), (2, -1), (2, 1), (0, 0)]]
    menus = [((1, 0), (0, 1), (-1, -1)), ((1, -1), (0, 1))]
    nu = (F(1, 3), F(2, 3))
    best = [[max(menu, key=lambda a: dot(a, t)) for t in theta] for menu in menus]

    def moments(p):
        mu = tuple(sum(w * t[i] for w, t in zip(p, theta)) for i in range(2))
        C = add(matsum((w, outer(t)) for w, t in zip(p, theta)), outer(mu), -1)
        M = matsum(
            (px * w, outer(a))
            for px, choices in zip(nu, best)
            for w, a in zip(p, choices)
        )
        return mu, C, M

    visited = 0
    interval_checks = 0

    def walk(p, depth):
        nonlocal visited, interval_checks
        visited += 1
        mu, C, M = moments(p)
        assert_psd_2x2(C)
        assert_psd_2x2(M)
        next_c, next_m, cc = [], [], []
        regret = F(0)
        for px, menu, choices in zip(nu, menus, best):
            for a in menu:
                prob = px * sum(w for w, b in zip(p, choices) if b == a)
                if not prob:
                    continue
                c = mv(C, a)
                cc.append((prob, outer(c)))
                regret += prob * sum(
                    w * (dot(t, b) - dot(t, a)) for w, t, b in zip(p, theta, choices)
                )
                for y in (-1, 1):
                    joint = [w * (1 + y * dot(t, a)) / 2 for w, t in zip(p, theta)]
                    mass = sum(joint)
                    if not mass:
                        continue
                    post = tuple(w / mass for w in joint)
                    _, Cp, Mp = moments(post)
                    next_c.append((prob * mass, Cp))
                    next_m.append((prob * mass, Mp))
                    if depth:
                        walk(post, depth - 1)
        check(sum(w for w, _ in next_m) == 1, "prob sum")
        check(matsum(next_m) == M, "martingale M")
        assert_psd_2x2(add(add(C, matsum(next_c), -1), matsum(cc), -1))
        check(0 <= regret and regret**2 <= 2 * trprod(C, M), "regret^2 <= 2 tr(CM)")
        check(trprod(C, M) <= 1, "tr(CM) <= 1")

        # Exact rational verification of Lemma 14 at q = 1/2 and q = 3/4 via 4th-root intervals.
        Minv = inv_2x2(M)
        terms = []
        for px, menu, choices in zip(nu, menus, best):
            for a in menu:
                weights = [w * (b == a) for w, b in zip(p, choices)]
                mass = sum(weights)
                if not mass:
                    continue
                u = tuple(
                    sum(w * t[i] for w, t in zip(weights, theta)) / mass - mu[i]
                    for i in range(2)
                )
                ell = dot(a, mv(Minv, a))
                v_xi = px * mass * ell
                check(0 <= v_xi <= 1, "v_xi <= 1")
                uMu = dot(u, mv(M, u))
                r4_lo, r4_hi = rational_fourth_root_interval(mass)
                terms.append((px, mass, ell, uMu, r4_lo, r4_hi))
        check(sum(px * m * ell for px, m, ell, _, _, _ in terms) == F(2), "sum v_xi == 2")

        # q = 1/2: m^q = r4^2, m^(2-q) = m * r4^2; q = 3/4: m^q = r4^3, m^(2-q) = m * r4.
        for q_num in (2, 3):
            lam_lo = F(0)
            lam_hi = F(0)
            gam_lo = F(0)
            for px, m, ell, uMu, r4_lo, r4_hi in terms:
                exp_lam = 4 - q_num  # 2 - q = 1 + (4 - q_num)/4
                lam_lo += px * m * (r4_lo**exp_lam) * ell
                lam_hi += px * m * (r4_hi**exp_lam) * ell
                gam_lo += px * (r4_lo**q_num) * uMu
            check(lam_hi <= F(2), f"exact Lambda_q <= D for q={q_num}/4")
            check(regret**2 <= lam_lo * gam_lo, f"exact Lemma 14 CS for q={q_num}/4")
            interval_checks += 1

    walk((F(1, 10), F(2, 10), F(3, 10), F(4, 10)), 2)
    return visited, interval_checks


def check_field_graphs(q, poly):
    """Verify GF(q) axioms and degree-<=2 polynomial graph intersection <= 2."""
    def mul(x, y):
        out = 0
        while y:
            if y & 1:
                out ^= x
            x <<= 1
            y >>= 1
            if x >= q:
                x ^= poly
        return out

    times = [[mul(x, y) for y in range(q)] for x in range(q)]
    for x in range(1, q):
        check(sorted(times[x]) == list(range(q)), "invertible nonzero")
    for x, y, z in product(range(q), repeat=3):
        check(times[x][y] == times[y][x], "comm")
        check(times[x][times[y][z]] == times[times[x][y]][z], "assoc")
        check(times[x][y ^ z] == times[x][y] ^ times[x][z], "dist")
    for a, b, c in product(range(q), repeat=3):
        common = sum((times[x][times[a][x] ^ b] ^ c) == 0 for x in range(q))
        if a or b or c:
            check(common <= 2, "at most 2 roots")
        else:
            check(common == q, "zero poly")
    return q**3


def fit_parameters(d, K, S):
    """Return (n, m, h, N) from the four-regime construction of Lemma 19."""
    D = min(d, K * S) if S is not None else d
    b = min(D, K.bit_length() - 1)
    if S is None or S >= D // b:
        return D // b, b, 1, 2
    a = D // S
    check(b == K.bit_length() - 1 and b <= a <= K, "regime 2-4 precondition")
    if a < 64:
        return S, b, 1, 2
    if K <= a**3:
        q = 1 << (isqrt(a // 2).bit_length() - 1)
        return S, 1, q * q, min(K, q**3)
    m = max(j for j in range(1, a // 16 + 1) if a ** (3 * j) <= K * K * j ** (3 * j))
    q = 1 << (isqrt(a // m).bit_length() - 1)
    return S, m, q * q, q**3


def check_parameter_fitting():
    """Exact integer verification of Lemma 19 and its (log 2)/384 constant across distinct triples."""
    triples = set()
    dims = [1, 2, 3, 8, 16, 61, 63, 64, 65, 89, 127, 128, 190, 251, 256, 357, 511, 512, 1024]
    for d in dims:
        for S in [1, 2, 3, 4, 7, 16, d, d + 1, None]:
            a = max(1, d // S) if S is not None else d
            ks = {2, 3, 5, 9, 11, 15, 31, 64, 257, 1024, 32768}
            ks.update(2**j for j in [1, 2, 3, 4, 8, 16, 32, 64, 128, 256, a, a + 1])
            ks.update(a**j + k for j in range(1, 4) for k in (-1, 0, 1))
            for K in ks:
                if K >= 2:
                    triples.add((d, K, S))

    for d, K, S in sorted(triples, key=lambda x: (x[0], x[1], -1 if x[2] is None else x[2])):
        n, m, h, N = fit_parameters(d, K, S)
        D = min(d, K * S) if S is not None else d
        check(n >= 1 and (S is None or n <= S), "n bounds")
        check(m * h * n <= D, "nmh <= D")
        check(N**m <= K, "N^m <= K")
        check(
            (h, N) == (1, 2)
            or (h >= 16 and isqrt(h) ** 2 == h and 2 * h <= N <= isqrt(h) ** 3),
            "block params",
        )
        check(n * m * h * 64 >= D, "nmh >= D/64")
        B_floor = (N // h).bit_length() - 1
        check(B_floor >= 1, "B >= 2")
        # Pure integer upper bound on L: since ln(x) <= bit_length(x) for integer x >= 1,
        # L <= L_upper, while ln(B) >= (ln 2) * B_floor. Thus 384 * n*m^2*h * B_floor >= D * L_upper
        # certifies n*m^2*h * ln(B) >= (ln 2 / 384) * D * L with zero floating-point arithmetic.
        if S is not None:
            L_upper = min(D, 1 + K.bit_length(), 1 + (K * S // D).bit_length())
        else:
            L_upper = min(D, 1 + K.bit_length())
        check(384 * n * m * m * h * B_floor >= D * L_upper, "exact integer 384 constant")
    return len(triples)


def check_stopped_lr_binary_and_gf4():
    """Exact rational verification of Lemma 17 and Lemma 18 on:
    (1) T=2 binary enumeration for every tau in {1, 2, 3},
    (2) GF(4) full stopped tree at H=1 (k=1) and H=6 (k=2) exercising both active
        unstopped steps and early-stopped frozen continuation rounds."""
    # (1) T=2 binary enumeration for tau in {1, 2, 3} with u=0, w=eta=1/64.
    eta_b = F(1, 64)
    expected_m2 = {
        1: F(1),
        2: F(4097, 4096),
        3: F(16785409, 16777216),
    }
    for tau in (1, 2, 3):
        total_m2 = F(0)
        for y1, y2 in product((-1, 1), repeat=2):
            prob_q = F(1, 4)
            # Step 1 (t=1):
            l1 = (1 + y1 * eta_b) if 1 < tau else F(1)
            # Step 2 (t=2):
            l2 = l1 * ((1 + y2 * eta_b) if 2 < tau else F(1))
            total_m2 += prob_q * (l2**2)
        check(total_m2 == expected_m2[tau], f"binary T=2 tau={tau} exact 2nd moment")
        # Verify step-by-step conditional supermartingale E_Q[S_hat_t | G_{t-1}^+] <= S_hat_{t-1}:
        # For t < tau, factor is 1 + eta_b^2 <= 1 + 2*eta_b^2 <= exp(2*eta_b^2);
        # for t >= tau, multiplier is identically 1.
        for t in (1, 2):
            if t < tau:
                fac = sum(F(1, 2) * ((1 + y * eta_b) ** 2) for y in (-1, 1))
                check(fac == 1 + eta_b**2 <= 1 + 2 * eta_b**2, f"binary step t={t}")
            else:
                fac = sum(F(1, 2) * F(1) for _ in (-1, 1))
                check(fac == F(1), f"binary frozen step t={t}")

    # (2) GF(4) full tree checks at H=1 (k=1) and H=6 (k=2) with early stopping + frozen steps.
    q, h, N, B = 4, 16, 64, 4

    def mul4(x, y):
        out = 0
        while y:
            if y & 1:
                out ^= x
            x <<= 1
            y >>= 1
            if x >= 4:
                x ^= 7
        return out

    polys = list(product(range(4), repeat=3))
    check(len(polys) == N, "N=64")

    def inner4(i, j):
        a1, b1, c1 = polys[i]
        a2, b2, c2 = polys[j]
        a, b, c = a1 ^ a2, b1 ^ b2, c1 ^ c2
        return sum((mul4(x, mul4(a, x) ^ b) ^ c) == 0 for x in range(4))

    eta = F(1, 64)
    u = F(1, 100)

    # Adaptive policy that concentrates on a small subset of arms to exercise early stopping
    # and frozen continuation rounds cleanly on H=6.
    def policy(hist):
        if not hist:
            return 0
        if len(hist) == 1:
            return 0 if hist[0] == 1 else 1
        return (hist[-1] == 1) * 1 + (sum(1 for s in hist if s == 1) % 4)

    summary = {}
    for H in (1, 6):
        k = (4 * H + h - 1) // h
        max_e_l2 = F(0)
        sum_pj_ej = F(0)
        sum_q_ej = F(0)
        active_steps = 0
        stop_events = 0
        frozen_steps = 0

        for j in range(N):
            e_l2 = F(0)
            pj_ej = F(0)
            q_ej = F(0)

            def dfs(t, hist, prob_q, lr, hits, stopped):
                nonlocal e_l2, pj_ej, q_ej, active_steps, stop_events, frozen_steps
                if t == H:
                    e_l2 += prob_q * (lr**2)
                    if stopped:
                        pj_ej += prob_q * lr
                        q_ej += prob_q
                    return
                if stopped:
                    # Frozen continuation step: multiplier identically 1.
                    frozen_steps += 1
                    dfs(t + 1, hist, prob_q, lr, hits, True)
                    return
                act = policy(hist)
                if act == j and hits + 1 == k:
                    # Stopping time tau = t + 1 (just before Y_{t+1}): multiplier is 1.
                    stop_events += 1
                    dfs(t + 1, hist, prob_q, lr, hits + 1, True)
                    return
                new_hits = hits + (1 if act == j else 0)
                w = eta * F(inner4(act, j), q)
                cond_factor = F(0)
                for s in (-1, 1):
                    pq_step = (1 + s * u) / 2
                    pp_step = (1 + s * (u + w)) / 2
                    cond_factor += pq_step * ((pp_step / pq_step) ** 2)
                    dfs(
                        t + 1,
                        hist + (s,),
                        prob_q * pq_step,
                        lr * (pp_step / pq_step),
                        new_hits,
                        False,
                    )
                check(cond_factor == 1 + w * w / (1 - u * u), "exact cond factor")
                check(cond_factor <= 1 + 2 * w * w, "supermartingale step bound")
                active_steps += 1

            dfs(0, (), F(1), F(1), 0, False)
            # B^(1/4) = 4^(1/4) = sqrt(2); check e_l2^2 <= 2 in exact rationals!
            check(e_l2 * e_l2 <= F(2), "exact E_Q[L_tau^2]^2 <= sqrt(B) = 2")
            if e_l2 > max_e_l2:
                max_e_l2 = e_l2
            sum_pj_ej += pj_ej
            sum_q_ej += q_ej

        avg_pj = sum_pj_ej / N
        avg_q = sum_q_ej / N
        check(avg_q <= F(1, 4 * B), "avg Q(E_j) <= 1/(4B)")
        check(avg_pj <= F(1, 2), "avg P_j(E_j) <= 1/2")
        if H == 6:
            check(stop_events > 0 and frozen_steps > 0, "early stopping & frozen steps exercised")
        summary[H] = (active_steps, stop_events, frozen_steps, avg_pj)
    return summary


def check_real_to_sign_compression():
    """Exact full-tree check of real-to-sign compression equivalence (Section 5)."""
    feats = [
        [(F(1), F(0)), (F(0), F(1))],
        [(F(1, 2), F(1, 2)), (F(1, 2), F(-1, 2))],
    ]
    nu = (F(1, 3), F(2, 3))
    comp = (0, 1)

    def sigma(chist, x):
        if not chist:
            return F(2, 5) if x == 0 else F(3, 4)
        x1, i1, sy1 = chist[0]
        return F(4, 5) if (x1 + i1 + (1 if sy1 == 1 else 0) + x) % 2 == 0 else F(1, 5)

    theta1 = (F(1, 2), F(-1, 4))

    def theta2_adv(x1, i1, y1):
        if y1 == -1:
            return (F(-1, 2), F(1, 4))
        if y1 == 0:
            return (F(1, 4), F(1, 2))
        return (F(1, 2), F(1, 2))

    def real_law(m):
        return [(-1, (1 - 2 * m) / 4), (0, F(1, 2)), (1, (1 + 2 * m) / 4)]

    real_regret = F(0)
    chist_mass = {}
    chist_theta2_sum = {}
    real_traj_prob = {}

    for x1 in (0, 1):
        p0_1 = sigma((), x1)
        for i1, pi1 in ((0, p0_1), (1, 1 - p0_1)):
            m1 = dot(feats[x1][i1], theta1)
            gap1 = dot(feats[x1][comp[x1]], theta1) - m1
            for y1, py1 in real_law(m1):
                t2 = theta2_adv(x1, i1, y1)
                for sy1 in (-1, 1):
                    psy1 = F(1 + sy1 * y1, 2)
                    w1 = nu[x1] * pi1 * py1 * psy1
                    if not w1:
                        continue
                    ch1 = ((x1, i1, sy1),)
                    chist_mass[ch1] = chist_mass.get(ch1, F(0)) + w1
                    prev = chist_theta2_sum.get(ch1, (F(0), F(0)))
                    chist_theta2_sum[ch1] = (prev[0] + w1 * t2[0], prev[1] + w1 * t2[1])
                    for x2 in (0, 1):
                        p0_2 = sigma(ch1, x2)
                        for i2, pi2 in ((0, p0_2), (1, 1 - p0_2)):
                            m2 = dot(feats[x2][i2], t2)
                            gap2 = dot(feats[x2][comp[x2]], t2) - m2
                            for y2, py2 in real_law(m2):
                                for sy2 in (-1, 1):
                                    psy2 = F(1 + sy2 * y2, 2)
                                    w2 = w1 * nu[x2] * pi2 * py2 * psy2
                                    if not w2:
                                        continue
                                    key = (x1, i1, sy1, x2, i2, sy2)
                                    real_traj_prob[key] = real_traj_prob.get(key, F(0)) + w2
                                    real_regret += w2 * (gap1 + gap2)

    bar_theta2 = {
        ch: (s[0] / chist_mass[ch], s[1] / chist_mass[ch])
        for ch, s in chist_theta2_sum.items()
    }

    sign_regret = F(0)
    sign_traj_prob = {}
    for x1 in (0, 1):
        p0_1 = sigma((), x1)
        for i1, pi1 in ((0, p0_1), (1, 1 - p0_1)):
            m1 = dot(feats[x1][i1], theta1)
            gap1 = dot(feats[x1][comp[x1]], theta1) - m1
            for sy1 in (-1, 1):
                w1 = nu[x1] * pi1 * (1 + sy1 * m1) / 2
                if not w1:
                    continue
                ch1 = ((x1, i1, sy1),)
                bt2 = bar_theta2[ch1]
                for x2 in (0, 1):
                    p0_2 = sigma(ch1, x2)
                    for i2, pi2 in ((0, p0_2), (1, 1 - p0_2)):
                        m2 = dot(feats[x2][i2], bt2)
                        gap2 = dot(feats[x2][comp[x2]], bt2) - m2
                        for sy2 in (-1, 1):
                            w2 = w1 * nu[x2] * pi2 * (1 + sy2 * m2) / 2
                            if not w2:
                                continue
                            key = (x1, i1, sy1, x2, i2, sy2)
                            sign_traj_prob[key] = w2
                            sign_regret += w2 * (gap1 + gap2)

    check(real_traj_prob == sign_traj_prob, "trajectory probabilities")
    check(real_regret == sign_regret, "exact regrets")
    return len(real_traj_prob), real_regret


def check_scalar_constants():
    """Exact rational checks of scalar inequalities used in Sections 2-5."""
    check(16 * 4 * 4 <= 64**2, "16*4/(64^2) <= 1/4")
    check(1 / (1 - F(2 * 3, 64**2)) <= F(17, 16), "binary second moment")
    for u, w in product(range(-8, 9), repeat=2):
        u, w = F(u, 64), F(w, 64)
        second = sum((1 + s * (u + w)) ** 2 / (2 * (1 + s * u)) for s in (-1, 1))
        check(second == 1 + w * w / (1 - u * u), "LR 2nd moment")
        check(second <= 1 + 2 * w * w, "LR 2nd moment bound")
    for z0 in range(40):
        b = F(z0, 7)
        for i in range(4, 8):
            q = F(i, 8)
            check(1 - q + q * b**8 - b**i >= (1 - q) * (b**4 - 1) ** 2, "Tsallis-Hellinger")
    for num in range(100):
        u = F(num, 100)
        check((1 - u) ** 2 * (1 + 2 * u) <= 1, "cubic recurrence")
    for h in (16, 64, 256, 1024):
        for H in range(1, 600):
            k = (4 * H + h - 1) // h
            check((k - 1) * h < 4 * H <= k * h, "ceil bounds")
            check(4 * H <= H * h // 4, "h >= 16 bound")
    check(64 * 16 == 1024, "64*16")
    for i in range(-32, 33):
        y = F(i, 32)
        check(sum(s * (1 + s * y) / 2 for s in (-1, 1)) == y, "sign compression")


if __name__ == "__main__":
    check_scalar_constants()
    we_outcomes = check_worked_example()
    tie_M1 = check_tie_breaking_projection()
    tree_nodes, lev_intervals = check_posterior_tree()
    field_counts = [check_field_graphs(q, f) for q, f in ((4, 7), (8, 11), (16, 19), (32, 37))]
    fit_cases = check_parameter_fitting()
    lr_summary = check_stopped_lr_binary_and_gf4()
    comp_paths, comp_reg = check_real_to_sign_compression()
    print(f"worked_example_outcomes {we_outcomes}")
    print(f"tie_breaking_M1 {tie_M1}")
    print(f"posterior_tree_nodes {tree_nodes} exact_leverage_interval_checks {lev_intervals}")
    print(f"field_graph_counts {field_counts}")
    print(f"parameter_fitting_distinct_cases {fit_cases} exact_384_integer_bound OK")
    print(f"stopped_lr_gf4_H1 {lr_summary[1][:3]} H6 {lr_summary[6][:3]}")
    print(f"real_to_sign_paths {comp_paths} exact_regret {comp_reg}")
    print("PASS")
