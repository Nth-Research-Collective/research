"""Deterministic, dependency-free exact verifier for partial-class-private-learning.

Run with: python3 -I -B verify_partial_private.py (Python 3.10+).
Uses only exact integer and rational (fractions.Fraction) arithmetic; no floats.
Checks remain active even under python3 -O via explicit check() helper.

Universal claims rely on the proofs in partial-class-private-learning.tex.
This script cross-checks every finite construction, algebraic identity,
conditional law, privacy inequality (both replacement and add/remove DP),
joint probe independence, vote sensitivity, and rational constant bound.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb


def check(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise AssertionError(msg)


def cube(d: int):
    return product(range(2), repeat=d)


def dot(u: int, v: int) -> int:
    return (u & v).bit_count() % 2


def graph_and_dimension_checks() -> None:
    """Verify Lemma 4 (partial binary, lifted total, and k-list classes) on all 64 four-vertex graphs."""
    n = 4
    pairs = list(combinations(range(n), 2))
    for bits in cube(len(pairs)):
        E = dict(zip(pairs, bits))

        def valid(h):
            return all(
                (h[i] != 1 or h[j] != 1 or edge)
                and ({h[i], h[j]} != {1, 2} or not edge)
                for (i, j), edge in E.items()
            )

        def labels(H, i):
            return {h[i] for h in H} - {0}

        def verify_one_mistake(H, k):
            # Every vertex takes all k+1 defined labels.
            check(all(len(labels(H, i)) == k + 1 for i in range(n)), "LD_k >= 1 failed")
            # Conditioning on label 1 eliminates at least one label at every vertex.
            for i in range(n):
                V = [h for h in H if h[i] == 1]
                for j in range(n):
                    check(len(labels(V, j)) <= k, "LD_k <= 1 failed")
                    if i != j:
                        forbidden = 2 if E[tuple(sorted((i, j)))] else 1
                        check(forbidden not in labels(V, j), "one-mistake rule failed")
            # Explicit MD_k = 1 check on all ordered pairs and all label orderings.
            for i, j in permutations(range(n), 2):
                proj = {(h[i], h[j]) for h in H}
                for order in permutations(range(1, k + 2)):
                    pos = {lab: idx for idx, lab in enumerate(order)}
                    monotone_pairs = {
                        (a, b)
                        for a in range(1, k + 2)
                        for b in range(1, k + 2)
                        if pos[a] <= pos[b]
                    }
                    check(not monotone_pairs.issubset(proj), "MD_k = 1 violated")

        # Partial binary class (0 denotes star / undefined).
        H_part = [h for h in product(range(3), repeat=n) if valid(h)]
        verify_one_mistake(H_part, 1)

        # Lifted total class with unique completion labels.
        G_tot = tuple(tuple(y if y else (idx + 3) for y in h) for idx, h in enumerate(H_part))

        @lru_cache(None)
        def ld(V):
            if not V:
                return -1
            ans = 0
            for i in range(n):
                parts = defaultdict(list)
                for h in V:
                    parts[h[i]].append(h)
                if len(parts) >= 2:
                    depths = sorted((ld(tuple(t)) for t in parts.values()), reverse=True)
                    ans = max(ans, 1 + depths[1])
            return ans

        check(ld(G_tot) == 2, "lifted total LD == 2 failed")

        # Total (k+1)-label k-list classes for q in {3, 4} (k in {2, 3}).
        for q in (3, 4):
            V_list = [h for h in product(range(1, q + 1), repeat=n) if valid(h)]
            verify_one_mistake(V_list, q - 1)

    print("1. Lemma 4 (all 64 four-vertex graphs: partial, lifted LD=2, k-list LD_k=MD_k=1) OK")


def worked_example_and_conditioning_checks() -> None:
    """Verify Example 5 (G_{2,1}, 8 vertices) and Lemma 6 conditioning on all 3-bucket D=2 tuples."""
    # Worked example G_{2,1}: N=2, D=1, 8 vertices (4 per bucket).
    b1 = [(1, z, p) for z in (0, 1) for p in (0, 1)]
    b2 = [(2, z, p) for z in (0, 1) for p in (0, 1)]
    check(len(b1) + len(b2) == 2 * 2 ** (1 + 2 - 1) == 8, "G_{2,1} size mismatch")
    edge_counts = Counter(
        (z1 & z2) ^ p12 ^ p21 for (_, z1, p12), (_, z2, p21) in product(b1, b2)
    )
    check(edge_counts == {0: 8, 1: 8}, "G_{2,1} edge balance failed")

    # Lemma 2 at N=3, D=2: enumerate all vertex triples and check both conditional laws.
    d = 2
    vertices = list(product(range(1 << d), range(2), range(2)))
    split = defaultdict(Counter)
    for (u, a, p), (v, b, q), (w, l, h) in product(vertices, repeat=3):
        B = (dot(u, w) ^ p ^ l, dot(v, w) ^ q ^ h, dot(u, v) ^ a ^ b)
        split[B, (w, l, h)][(u, a, v, b)] += 1
    check(len(split) == 8 * len(vertices), "Lemma 6 conditioning bucket count failed")
    for ((_, _, bit), _), hist in split.items():
        check(len(hist) == (1 << (2 * d + 1)), "Lemma 6 support size failed")
        check(
            all(freq == 1 and (dot(u, v) ^ a ^ b) == bit for (u, a, v, b), freq in hist.items()),
            "Lemma 6 uniform conditional law failed",
        )
    print("2. Example 5 (G_{2,1}) and Lemma 6 conditioning (N=3, D=2) OK")


def sharp_walsh_switching_checks() -> None:
    """Verify Walsh orthogonality, Lemma 7 (|Delta| <= L*2^{-D/2} + eta), and sharpness witnesses."""
    for d in range(1, 7):
        n = 1 << d
        for u, v in product(range(n), repeat=2):
            val = sum((-1) ** dot(u ^ v, x) for x in range(n))
            check(val == n * (u == v), "Walsh orthogonality failed")

    # Exhaustive check of sharp pointwise (|Tg| <= 1/2) and L2 (E|Tg|^2 <= 2^{-D}/4) bounds.
    for d in (1, 2):
        n = 1 << d
        U = list(product(range(n), range(2)))
        signs = [[(-1) ** (dot(u, v) ^ a ^ b) for v, b in U] for u, a in U]
        check(all(sum(row) == 0 for row in signs), "Walsh row zero-sum failed")
        for g in cube(2 * n):
            # Tg(r) = raw[r] / (2*n)
            raw = [sum(x * y for x, y in zip(row, g)) for row in signs]
            check(max(map(abs, raw)) <= n, "sharp pointwise |Tg| <= 1/2 failed")
            w_sq = sum((g[2 * i] - g[2 * i + 1]) ** 2 for i in range(n))
            check(sum(x * x for x in raw) == 2 * n * w_sq, "Parseval identity failed")
            # E_r |Tg(r)|^2 = sum(raw^2) / (2*n)^3 = w_sq / (4*n^2) <= 1 / (4*n) = 2^{-D}/4.
            check(sum(x * x for x in raw) <= 2 * n * n, "sharp L2 bound E|Tg|^2 <= 2^{-D}/4 failed")

    # Exhaustive rational two-output subdistributions at D=1 verifying sharp |Delta| <= L*2^{-1/2} + eta.
    u = list(product(range(2), repeat=2))
    K = [[(-1) ** (dot(r, c) ^ a ^ b) for c, b in u] for r, a in u]
    for Q0, L in ((F(1, 3), 1), (F(1, 2), 2), (F(1, 4), 3)):
        Q = [Q0, 1 - Q0]
        for P in product([(0, 0), (0, 1), (1, 0), (0, 2), (2, 0), (1, 1)], repeat=4):
            excess = max(sum(max(F(0), F(row[i], 2) - L * Q[i]) for i in range(2)) for row in P)
            # Maximize |Delta| over all g_f in [0,1]^4: Delta = (1/8) sum_{c,f} g_f(c) a_{c,f},
            # where sum a = 0 so max_{g in [0,1]} sum g*a = sum max(0, a).
            # P entries are scaled by 2, so divide by 16.
            a = [sum(K[r][c] * P[r][f] for r in range(4)) for c in range(4) for f in range(2)]
            check(sum(a) == 0, "kernel column zero-sum failed")
            gap = F(sum(max(0, x) for x in a), 16)
            # Lemma 7: max(0, gap - excess)^2 <= L^2 / 2 (since 2^{-D} = 1/2 at D=1).
            check(max(F(0), gap - excess) ** 2 <= F(L * L, 2), "Lemma 7 bound failed")

    # Direct sharpness witnesses noted in Lemma 7:
    # (a) D=2, L=1, eta=0: g(v,b) = (1 + (-1)^{v1*v2 + b})/2 with submass 1 where Tg > 0 attains |Delta| = 1/4 = (L/2)*2^{-D/2}.
    U2 = list(product(range(4), range(2)))
    g_sharp = [F(1 + (-1) ** (((v >> 1) & (v & 1)) ^ b), 2) for v, b in U2]
    K2 = [[(-1) ** (dot(u, v) ^ a ^ b) for v, b in U2] for u, a in U2]
    Tg_sharp = [sum(K2[r][c] * g_sharp[c] for c in range(8)) / F(8) for r in range(8)]
    check(all(abs(x) == F(1, 4) for x in Tg_sharp), "D=2 sharpness Tg != +-1/4")
    P_sharp = [F(1) if x > 0 else F(0) for x in Tg_sharp]
    plus_sum = sum(P_sharp[r] * g_sharp[c] for r in range(8) for c in range(8) if K2[r][c] == 1)
    minus_sum = sum(P_sharp[r] * g_sharp[c] for r in range(8) for c in range(8) if K2[r][c] == -1)
    delta_sharp = (plus_sum - minus_sum) / F(32)
    check(delta_sharp == F(1, 4), "D=2 multiplicative sharpness witness failed")
    # (b) L=0, eta in [0,1]: row-specific predictor with g_{f_r}(c) = 1{K(r,c)=1} and mass eta attains |Delta| = eta.
    for eta in (F(0), F(1, 3), F(1)):
        p_sum = sum(eta * (1 if K2[r][c] == 1 else 0) for r in range(8) for c in range(8) if K2[r][c] == 1)
        m_sum = sum(eta * (1 if K2[r][c] == 1 else 0) for r in range(8) for c in range(8) if K2[r][c] == -1)
        check((p_sum - m_sum) / F(32) == eta, "L=0 additive sharpness witness failed")

    print("3. Walsh orthogonality, Lemma 7 bound, and D=2 / L=0 sharpness witnesses OK")


def disambiguation_probe_checks() -> None:
    """Verify Theorem 11 probe shift uniformity, rank-s surjectivity, and full joint independence."""
    for d in range(1, 7):
        n = 1 << d
        for s in range(1, d + 1):
            marginals = [Counter() for _ in range(s)]
            for z in range(n):
                V = [z ^ (1 << a) for a in range(s)]
                for a, v in enumerate(V):
                    marginals[a][v] += 1
                pads = Counter(
                    tuple(dot(x, v) ^ b for v in V) for x, b in product(range(n), range(2))
                )
                check(
                    len(pads) == 2 ** s and set(pads.values()) == {2 ** (d + 1 - s)},
                    "probe linear map surjectivity failed",
                )
            check(all(set(h.values()) == {1} for h in marginals), "probe marginal uniformity failed")

    # Exhaustive full joint independence check at N=3, D=2, s=2 (test bucket j=2, outside i in {0,1}).
    d = 2
    n_vec = 1 << d
    outside_space = list(product(range(n_vec), range(n_vec), range(2), range(2)))
    for z_fresh in range(n_vec):
        v0, v1 = z_fresh ^ 1, z_fresh ^ 2
        for y0, y1 in product((1, 2), repeat=2):
            laws = []
            for l0, l1 in product((1, 2), repeat=2):
                hist = Counter()
                for z0, z1, p02, p12 in outside_space:
                    alt0 = (
                        int(y0 == 1 and l0 == 1) ^ dot(z0, v0) ^ p02,
                        int(y1 == 1 and l0 == 1) ^ dot(z1, v0) ^ p12,
                    )
                    alt1 = (
                        int(y0 == 1 and l1 == 1) ^ dot(z0, v1) ^ p02,
                        int(y1 == 1 and l1 == 1) ^ dot(z1, v1) ^ p12,
                    )
                    hist[(alt0, alt1)] += 1
                check(len(hist) == 16 and set(hist.values()) == {4}, "joint probe law not uniform")
                laws.append(hist)
            check(all(h == laws[0] for h in laws), "joint probe law depends on labels L")

    print("4. Theorem 11 probe uniformity, full row rank (D<=6), and joint independence (N=3,D=2,s=2) OK")


def constant_and_finite_graph_checks() -> None:
    """Verify all rational inequalities, counting bounds, binomial identities, and Theorem 1 finite-graph bounds."""
    # e < 3 and e^{2/7} < 2 via geometric majorants.
    check(2 + F(1, 2) / (1 - F(1, 3)) < 3, "e < 3 majorant failed")
    check(1 / (1 - F(2, 7)) < 2, "e^{2/7} < 2 majorant failed")
    check(F(1, 7) <= F(1, 4), "1/7 <= 1/4 failed")
    check(8 * 64 ** 2 <= 2 ** 32 and F(66, 64) ** 2 < 2, "base N=64 inductive inequality failed")
    check(F(7, 8) - 2 * (F(1, 64) + F(1, 32)) == F(25, 32) > F(1, 2), "DP finite constant failed")
    check(F(7, 8) - F(1, 8) / F(7, 8) - F(2, 64) == F(157, 224) > F(1, 2), "replicability finite constant failed")

    # Check Theorem 1 finite-graph bounds for all 1 <= m' <= m (with m >= max(8, q)).
    for q in (2, 3, 4, 8):
        for m in (max(8, q), max(8, q) + 4, 20):
            N = 8 * m
            D = 8 * m
            for mp in range(1, m + 1):
                tau = (1 - F(1, N)) ** mp
                # C = exp(mp * (e - 1) / (N - 1)) <= exp(2*mp / (N - 1)) <= exp(2/7) < 2.
                check(2 * mp <= F(2, 7) * (N - 1), "exponent bound for m' failed")
                C_upper = F(2)
                delta = F(1, 32 * q * mp)
                # Using sharp Lemma 3 (even unsharpened 2*C*(...) passes; check unsharpened).
                dp_lb = tau / q - 2 * C_upper * (F(N - 1, 1 << (D // 2)) + mp * delta)
                rep_lb = (tau - 2 * F(1, 16) / tau) / q - F(8 * (N - 1), 1 << (D // 2))
                check(dp_lb > F(1, 2 * q), f"DP finite bound failed at q={q}, m={m}, m'={mp}")
                check(rep_lb > F(1, 2 * q), f"Rep finite bound failed at q={q}, m={m}, m'={mp}")

    # Exact binomial moment-generating identities for Section 4.
    for m in range(1, 16):
        for p in (F(1, 2), F(1, 7), F(1, 8 * m - 1)):
            for s in (F(1), F(3, 2), F(3)):
                prob = [comb(m, t) * p ** t * (1 - p) ** (m - t) for t in range(m + 1)]
                b = 1 - p + p * s
                check(sum(x * s ** t for t, x in enumerate(prob)) == b ** m, "binomial MGF failed")
                check(
                    sum(x * sum(s ** a for a in range(t)) for t, x in enumerate(prob))
                    == p * sum(b ** a for a in range(m)),
                    "binomial geometric-sum identity failed",
                )

    # Disambiguation counting constants (Theorem 11).
    check(F(257, 256) ** 128 < 2, "(257/256)^128 < 2 failed")
    check(F(8, 1024) + F(2, 128) < F(1, 32), "Sauer-Shelah exponent failed")
    check(3 ** 2 * F(4, 3) ** 8 < 2 ** 7, "Hamming ball exponent failed")
    check(F(1, 32) + F(7, 8) - 1 == -F(3, 32), "union-bound exponent failed")
    check(F(1, 16) + F(1, 16) < (1 - F(1, 4096)) / 4, "Theorem 11 contradiction failed")
    check(8 * 129 <= 2 ** (4 * 129), "n/d conversion constant failed")
    check(F(1, 4) + F(1, 8) + F(1, 4) < 1, "Proposition 13 failure sum failed")

    for M in range(1, 14):
        for d in range(1, M + 1):
            check(
                sum(comb(M, j) for j in range(d + 1)) <= F(M, d) ** d * (1 + F(d, M)) ** M,
                "weighted binomial tail bound failed",
            )
        for p in product(range(M + 1), repeat=3):
            if sum(p) != M:
                continue
            norm = [F(x, M) for x in p]
            check(
                sum(x for x in norm if x < F(1, 2)) <= 2 * sum(x * (1 - x) for x in norm),
                "replicability retained mass bound failed",
            )

    print("5. Theorem 1 finite-graph bounds (all m'<=m), Theorem 11 constants, and binomial identities OK")


def vote_rule_checks() -> None:
    """Verify Propositions 12-13 vote sensitivity under BOTH replacement and add/remove, and BOTH tie-breakers."""
    def winner_fixed(seq):
        c = Counter(v for v in seq if v != 0)
        if not c:
            return (0, 0)
        t = sorted(((cnt, -obj) for obj, cnt in c.items()), reverse=True)
        top = t[0][0]
        second = t[1][0] if len(t) > 1 else 0
        return (-t[0][1], top - second)

    def winner_earliest(seq):
        c = Counter(v for v in seq if v != 0)
        if not c:
            return (0, 0)
        first_pos = {}
        for idx, v in enumerate(seq):
            if v != 0 and v not in first_pos:
                first_pos[v] = idx
        t = sorted(((cnt, -first_pos[obj], obj) for obj, cnt in c.items()), reverse=True)
        top = t[0][0]
        second = t[1][0] if len(t) > 1 else 0
        return (t[0][2], top - second)

    for fn in (winner_fixed, winner_earliest):
        for n in range(6):
            for seq in product(range(4), repeat=n):
                # Replacement at every position (needed for order-dependent earliest-block tie-break).
                w0, g0 = fn(seq)
                for pos in range(n):
                    for a in range(4):
                        seq2 = seq[:pos] + (a,) + seq[pos + 1 :]
                        w1, g1 = fn(seq2)
                        check(abs(g0 - g1) <= 2, "replacement vote gap sensitivity > 2")
                        check(w0 == w1 or max(g0, g1) <= 2, "replacement changed winner gap > 2")
                # Add/remove: insert one element at any position.
                for pos in range(n + 1):
                    for a in range(4):
                        seq_add = seq[:pos] + (a,) + seq[pos:]
                        wa, ga = fn(seq_add)
                        check(abs(g0 - ga) <= 1, "add/remove vote gap sensitivity > 1")
                        check(w0 == wa or max(g0, ga) <= 1, "add/remove changed winner gap > 1")

    print("6. Propositions 12-13 vote sensitivity (replacement & add/remove; fixed & earliest-block ties) OK")


def minimax_and_dp_checks() -> None:
    """Verify Theorem 2, Corollary 9, and Algorithm 1 (0,delta)-DP (replacement & add/remove)."""
    def value(a, p):
        m = len(a) - 1
        return sum(comb(m, t) * p ** t * (1 - p) ** (m - t) * a[t] for t in range(m + 1))

    def diff(a):
        return [(len(a) - 1) * (y - x) for x, y in zip(a, a[1:])]

    def log_concave(a):
        return all(y * y >= x * z for x, y, z in zip(a, a[1:], a[2:]))

    def average(a, p):
        return [(1 - p) * x + p * y for x, y in zip(a, a[1:])]

    # Exhaustive dataset-level (0, delta)-DP check on ALL replacement AND add/remove neighbors
    # with duplicate records and merged predictor outputs (0 = non-mistake; 1, 2 = distinct mistake predictors).
    def alg_dist(seq, delta):
        mistakes = [x for x in seq if x != 0]
        t = len(mistakes)
        u = min(F(1), delta * t)
        dist = defaultdict(F)
        dist[0] = 1 - u  # fallback predictor
        if t > 0:
            for x in mistakes:
                dist[x] += u / t
        return dist

    def tv_dist(d1, d2):
        keys = set(d1) | set(d2)
        return sum(abs(d1[k] - d2[k]) for k in keys) / 2

    for m in range(1, 6):
        all_m = list(product((0, 1, 2), repeat=m))
        all_prev = list(product((0, 1, 2), repeat=m - 1))
        for delta in (F(0), F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(1)):
            # Replacement neighbors of length m.
            for seq in all_m:
                d1 = alg_dist(seq, delta)
                check(sum(d1.values()) == 1, "universal rule not normalized")
                for pos in range(m):
                    for val in (0, 1, 2):
                        seq2 = seq[:pos] + (val,) + seq[pos + 1 :]
                        check(tv_dist(d1, alg_dist(seq2, delta)) <= delta, "replacement (0,delta)-DP failed")
            # Add/remove neighbors between length m-1 and length m.
            for seq_s in all_prev:
                ds = alg_dist(seq_s, delta)
                for pos in range(m):
                    for val in (0, 1, 2):
                        seq_l = seq_s[:pos] + (val,) + seq_s[pos:]
                        check(tv_dist(ds, alg_dist(seq_l, delta)) <= delta, "add/remove (0,delta)-DP failed")

    # Bernstein log-concavity, fallback tuning, and Corollary 5 bounds.
    for m in range(1, 13):
        for delta in sorted({F(0), F(1, m), F(1, 3), F(2, 5), F(1, 2), F(1), F(1, 2 * m), F(1, 5)}):
            lam = m * delta
            a = [max(F(0), 1 - delta * t) for t in range(m + 1)]
            for p in [F(i, 12) for i in range(13)]:
                f = value(a, p)
                b = a
                while len(b) > 3:
                    check(log_concave(b), "Bernstein step lost log-concavity")
                    b = average(b, p)
                check(log_concave(b), "final Bernstein triple not log-concave")
                fp = value(diff(a), p)
                fpp = value(diff(diff(a)), p) if m > 1 else F(0)
                if m > 1:
                    A, B, C = b
                    check(f == (1 - p) ** 2 * A + 2 * p * (1 - p) * B + p * p * C, "f identity failed")
                    check(fp == m * ((1 - p) * (B - A) + p * (C - B)), "f' identity failed")
                    check(fpp == m * (m - 1) * (A - 2 * B + C), "f'' identity failed")
                    check(
                        f * fpp / (m * (m - 1)) - (fp / m) ** 2 == A * C - B ** 2 <= 0,
                        "Bernstein log-concavity identity failed",
                    )
                check(fp <= 0 and f * fpp <= fp * fp, "f monotonicity/log-concavity failed")
                if lam <= 1:
                    check(f == 1 - lam * p, "linear regime f != 1 - m*delta*p")
                error = p * (f - max(F(0), 1 - lam * p))
                check(error >= 0 and error ** 2 <= p * p * delta ** 2 * m * p * (1 - p), "Corollary 9 error failed")
                check(error ** 2 <= lam ** 2 / (4 * m), "Corollary 9 regime 1 bound failed")
                if lam and lam * p <= 2:
                    check(error ** 2 <= 8 * delta / (lam ** 2), "Corollary 9 regime 2a bound failed")
                if lam * p > 2:
                    check(p * f <= F(4, m), "Corollary 9 regime 2b bound failed")

            for q in range(2, 9):
                z = F(1, q)
                if delta == 1:
                    star = min(z, F(1, m + 1))
                    check(star * value(a, star) == star * (1 - star) ** m, "delta=1 endpoint failed")
                    if star < z:
                        check(value(a, star) + star * value(diff(a), star) == 0, "delta=1 interior FOC failed")
                    else:
                        check(value(a, star) + star * value(diff(a), star) >= 0, "delta=1 boundary FOC failed")
                v = value(a, z)
                slope = value(diff(a), z)
                check(v > 0, "f(1/q) <= 0")
                c = max(F(0), (1 + z * slope / v) / q)
                check(0 <= c <= z, "fallback c out of [0, 1/q]")
                check(c + (1 - q * c) * z == z, "fallback value at z failed")
                if c:
                    check((1 - q * c) * v + z * slope == 0, "fallback derivative at z != 0")
                else:
                    check(v + z * slope <= 0, "c=0 slope condition failed")
                if lam <= 1:
                    check(z * v == z - lam * z * z, "exact minimax value for m*delta<=1 failed")
                opt = z if 2 * lam <= q else 1 / (2 * lam)
                check(
                    opt * (1 - lam * opt) == (z - lam * z * z if 2 * lam <= q else 1 / (4 * lam)),
                    "V_q(lambda) formula failed",
                )
                for p in [F(i, 12) for i in range(13)] + [opt]:
                    risk = (c + (1 - q * c) * p) * value(a, p)
                    if c or p >= z:
                        check(risk <= z * v, "tuned fallback exceeded z*f(z)")
                    if p <= z:
                        check(p * max(F(0), 1 - lam * p) <= opt * (1 - lam * opt), "V_q optimality failed")

    print("7. Theorem 2 exact minimax risk, Corollary 9 bounds, and Algorithm 1 (0,delta)-DP (replacement & add/remove) OK")


if __name__ == "__main__":
    for fn in (
        graph_and_dimension_checks,
        worked_example_and_conditioning_checks,
        sharp_walsh_switching_checks,
        disambiguation_probe_checks,
        constant_and_finite_graph_checks,
        vote_rule_checks,
        minimax_and_dp_checks,
    ):
        fn()
    print("PASS")
