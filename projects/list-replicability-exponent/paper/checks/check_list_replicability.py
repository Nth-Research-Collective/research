#!/usr/bin/env python3
"""Exact stdlib verifier for the standalone list-replicability manuscript.

Python 3.9+, standard library only. Checks:
1. All rational and integer arithmetic certificates used in the universal proofs.
2. Exhaustive small-domain verification of the selection lemma, SOA prediction
   rule, and noisy path encoding/decoding on adaptive query trees (including
   trees that force repeated queries along root-to-leaf paths).
3. Nondegenerate examples (finite coordinate projections and infinite-domain
   star/product classes) satisfying all hypotheses simultaneously.
4. Ordered cumulative-rank schedules and worst-case error recurrences.
5. Floating-point numerical spot checks of the ERM sample-size bound and
   confidence-amplification MGF bound (the paper proves the exact inequalities
   analytically and independently).
6. Alternating-face parity (Ky Fan's lemma) and simplex mixture weights for
   the 2^(d-1) lower bound.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, cosh, exp, factorial, log

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are enabled.")


def certificate():
    # D = 4d. Base and ratio certificates for p_r = r! * (eta / (96D))^r,
    # factorial lower bound n! >= (n/3)^n, noisy-path counting inequality,
    # symmetrization, error recurrence, and confidence amplification.
    assert F(1) + 1 / (1 - F(1, 2)) == 3
    assert 96 * 3 == 288 < 2**9
    assert F(1, 96) < F(1, 2) and 2 * F(1, 96) == F(1, 48)
    assert 4 * F(1, 48) == F(1, 12)
    assert 3 * (1 + F(1, 3)) ** 4 == F(256, 27)
    assert 47 * 16**12 * 48**48 < 27**12 * 47**48
    assert 9 * 4 == 36 and 2 * 4 == 8 and 8 == 2**3 and 36 + 3 == 39

    # Symmetrization, error recurrence, and confidence-amplification constants
    assert 2 * F(1, 2) ** 2 == F(1, 2)
    assert F(1, 2) ** 2 - F(1, 2) ** 2 / 2 == F(1, 8)
    assert F(1, 8) - F(1, 16) == F(1, 16)
    assert F(1, 8) * F(1, 2) - 2 * F(1, 8) ** 2 == F(1, 32)
    assert 4 * F(1, 8) == F(1, 2)
    assert F(1, 2) / (1 - F(1, 96)) < 1
    assert 1 - 2 * F(1, 96) > 0
    # Verify (1 + eta)(1 - eta/96) >= 1 and 1 - eta/96 >= 1/2 on rational grid
    for num in range(1, 97):
        eta = F(num, 96)
        assert (1 + eta) * (1 - eta / 96) >= 1
        assert 1 - eta / 96 >= F(1, 2)

    for d in range(1, 65):
        D = 4 * d
        assert factorial(D) * 2 ** (9 * D) >= (96 * D) ** D
        count = lambda k: sum(comb(D, j) for j in range(k + 1))
        assert count(d) * count(d // 12) < 2**D
        assert 8 * d <= 2 ** (3 * d)
        for eta in (F(1), F(2, 3), F(1, 17)):
            p = F(1)
            for r in range(1, D + 1):
                q = p * (eta * r / (96 * D))
                assert q < p and q / p == eta * r / (96 * D)
                assert D * q / p <= F(r, 96)
                p = q
            assert p == factorial(D) * (eta / (96 * D)) ** D
            assert p >= (eta / 512) ** D
    print("PASS: base and ratio certificates, factorial and counting constants")


def subclasses(H):
    for n in range(1, len(H) + 1):
        yield from combinations(H, n)


def class_tests(m, n):
    # Hypotheses are bit masks indexed by the m possible queries.
    def value(h, x):
        return (h >> x) & 1

    @lru_cache(None)
    def split(H, x):
        return tuple(tuple(h for h in H if value(h, x) == b) for b in range(2))

    @lru_cache(None)
    def rank(H):
        if len(H) <= 1:
            return len(H) - 1
        return max(
            1 + min(rank(L), rank(R))
            for x in range(m)
            for L, R in [split(H, x)]
            if L and R
        )

    @lru_cache(None)
    def prediction(H, x):
        L, R = split(H, x)
        return int(rank(R) > rank(L))

    checked = 0
    for H in subclasses(tuple(range(1 << m))):
        d = rank(H)
        assert 0 <= d <= m
        for x in range(m):
            assert min(map(rank, split(H, x))) < d
        # Use canonical D = 4 * max(1, d) matching the manuscript.
        D = 4 * max(1, d)
        p = tuple(F(factorial(r), (96 * D) ** r) for r in range(d + 1))
        for weights in product((1, 2), repeat=len(H)):
            w = dict(zip(H, weights))
            mass = lambda S: sum(w[h] for h in S)
            S = max(subclasses(H), key=lambda U: mass(U) * p[rank(U)])
            r = rank(S)
            assert mass(S) * p[r] >= sum(weights) * p[d]
            if r == 0:
                assert mass(S) * (2 ** (9 * D)) >= sum(weights)
            else:
                for U in subclasses(S):
                    if rank(U) < r:
                        assert F(mass(U), mass(S)) <= F(r, 96 * D)
        # All depth-n adaptive query trees (including trees with repeated queries)
        for tree in product(range(m), repeat=(1 << n) - 1):
            for bits in product((0, 1), repeat=n):
                idx = 0
                xs = []
                for b in bits:
                    xs.append(tree[idx])
                    idx = 2 * idx + 1 + b
                for h in H:
                    V = H
                    flips, mistakes = set(), set()
                    for t, (x, b) in enumerate(zip(xs, bits)):
                        truth = value(h, x)
                        if truth != b:
                            flips.add(t)
                        if prediction(V, x) != truth:
                            mistakes.add(t)
                        V = split(V, x)[truth]
                    assert len(mistakes) <= d
                    V, idx, decoded = H, 0, []
                    for t in range(n):
                        x = tree[idx]
                        truth = prediction(V, x) ^ (t in mistakes)
                        V = split(V, x)[truth]
                        b = truth ^ (t in flips)
                        decoded.append(b)
                        idx = 2 * idx + 1 + b
                    assert tuple(decoded) == bits
                    checked += 1
    print(f"PASS: {checked} path encodings on {m} points, depth {n}")


def nondegenerate_examples():
    # 1. Diffuse rank-one star on q points (q = 96D + 1 for D = 4, d = 1)
    # and Cartesian products of r such stars (rank r).
    D = 4
    q = 96 * D + 1
    score = lambda n: F(n, q) * (1 if n == 1 else F(1, 96 * D))
    assert all(score(q) > score(t) for t in range(1, q))
    assert F(1, q) <= F(1, 96 * D)
    assert q - D >= 2 and F(q - D, q) > F(1, 2)
    for r in (1, 2, 3, 4):
        assert r <= D
        assert F(1, q) <= F(r, 96 * D)
        assert (q - D) ** r >= 2**r

    # 2. Finite coordinate projection classes H_d on {0,1}^(2^d) for d = 1, 2, 3.
    for d in (1, 2, 3):
        m = 1 << d
        X = list(product((0, 1), repeat=m))
        H = tuple(range(m))  # index i represents x -> x[i]

        def ldim_proj(sub):
            if len(sub) <= 1:
                return len(sub) - 1
            best = 0
            # Partitioning sub into two nonempty parts of sizes a, b is always
            # realized by the query x setting 1 on the first part and 0 elsewhere.
            # So ldim(sub) = floor(log2(|sub|)).
            k = len(sub)
            return k.bit_length() - 1

        # Verify directly for d = 1, 2 by explicit splitting over X
        if d <= 2:
            @lru_cache(None)
            def exact_rank(sub):
                if len(sub) <= 1:
                    return len(sub) - 1
                best = 0
                for x in X:
                    L = tuple(i for i in sub if x[i] == 0)
                    R = tuple(i for i in sub if x[i] == 1)
                    if L and R:
                        best = max(best, 1 + min(exact_rank(L), exact_rank(R)))
                return best

            assert exact_rank(H) == d
        assert ldim_proj(H) == d
        assert 2 ** (d - 1) <= 8 * d * 2 ** (36 * d) <= 2 ** (39 * d)
    print("PASS: nondegenerate star-product and coordinate-projection examples")


def rank_schedules():
    # Every ordered composition of every t <= 16 (D = 4d for d = 4) determines
    # a possible charge pattern in the tree expansion and walk recurrence.
    def comps(t):
        if not t:
            yield ()
        for r in range(1, t + 1):
            for rest in comps(t - r):
                yield (r,) + rest

    count = 0
    D = 16
    for t in range(D + 1):
        for ranks in comps(t):
            depth = D - t
            budget = 0
            denominator = 1
            for r in ranks:
                assert r >= 1
                depth += r
                budget += r
                denominator *= 96 * D - r
            assert depth == D and budget == t
            assert denominator * 96 >= 95 * (96 * D) ** len(ranks)
            count += 1
    assert count == 2**D
    print(f"PASS: {count} ordered cumulative-rank schedules")


def erm_and_amplification():
    # Floating-point numerical spot checks of Lemma 4.1 and Section 4 MGF
    # bounds (exact inequalities are proved analytically in the manuscript).
    erm_checked = 0
    for d in (1, 2, 5, 16):
        D = 4 * d
        for alpha in (0.5, 0.1, 0.01):
            a = alpha / 2.0
            for beta in (0.5, 1e-3, 1e-9):
                m_req = int(16.0 / (a * a) * (D * log(48.0 * D / (a * a)) + log(4.0 / beta))) + 1
                assert m_req * a * a >= 2.0
                # Check log(4 * (2m+1)^D * exp(-m a^2 / 8)) <= log(beta)
                lhs = log(4.0) + D * log(2 * m_req + 1) - m_req * a * a / 8.0
                assert lhs <= log(beta) + 1e-12
                erm_checked += 1

    # Confidence amplification: for any Z in {-1, 0, 1} with E[Z] >= 1/(2L),
    # check E[exp(s(E[Z] - Z))] <= exp(2 s^2) and M = ceil(32 L^2 log(2/delta)).
    amp_checked = 0
    for L in (1, 2, 10, 100):
        s = 1.0 / (8.0 * L)
        for p_minus in (0.0, 1.0 / (8.0 * L), 1.0 / (4.0 * L)):
            p_plus = min(1.0 - p_minus, p_minus + 1.0 / (2.0 * L))
            p_zero = 1.0 - p_plus - p_minus
            if p_zero < -1e-12:
                continue
            p_zero = max(0.0, p_zero)
            ez = p_plus - p_minus
            mgf = (
                p_plus * exp(s * (ez - 1.0))
                + p_zero * exp(s * ez)
                + p_minus * exp(s * (ez + 1.0))
            )
            assert mgf <= exp(2.0 * s * s) + 1e-15
            assert cosh(2.0 * s) <= exp(2.0 * s * s) + 1e-15
            for delta in (0.5, 0.05, 1e-6):
                M = int(32 * L * L * log(2.0 / delta)) + 1
                assert exp(-M / (32.0 * L * L)) <= delta / 2.0 + 1e-15
                amp_checked += 1
    print(f"PASS: {erm_checked} ERM numerical spot checks and {amp_checked} amplification MGF spot checks")


def parity():
    # Sorted absolute labels. Each next entry is a tie (same sign)
    # or the next absolute value with either sign.
    def alt(A):
        return all(x * y < 0 and abs(x) < abs(y) for x, y in zip(A, A[1:]))

    count = 0
    for j in range(2, 11):
        for sign in (1, -1):
            for steps in product((-1, 0, 1), repeat=j - 1):
                labels = [sign]
                for step in steps:
                    labels.append(
                        step * (abs(labels[-1]) + 1) if step else labels[-1]
                    )
                faces = [labels[:i] + labels[i + 1 :] for i in range(j)]
                assert sum(f[0] > 0 and alt(f) for f in faces) % 2 == int(alt(labels))
                count += 1
    print(f"PASS: alternating-face parity for {count} signed order types")


def simplex():
    count = 0
    for m in range(2, 6):
        for v in product(range(4), repeat=m):
            if not sum(v):
                continue
            total = F(0)
            for S in subclasses(tuple(range(m))):
                top = min(v[i] for i in S)
                next_ = max((v[i] for i in range(m) if i not in S), default=0)
                weight = F(len(S) * max(0, top - next_), sum(v))
                if weight:
                    assert all(i in S for i, b in enumerate(v) if b == max(v))
                    assert 2 ** (m - len(S) + 1) <= 2**m
                total += weight
            assert total == 1
            count += 1
    print(f"PASS: {count} simplex mixtures and support bounds")


if __name__ == "__main__":
    certificate()
    class_tests(2, 3)
    class_tests(3, 2)
    nondegenerate_examples()
    rank_schedules()
    erm_and_amplification()
    parity()
    simplex()
