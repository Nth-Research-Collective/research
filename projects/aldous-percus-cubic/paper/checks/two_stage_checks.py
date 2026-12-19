#!/usr/bin/env python3
"""Exact finite diagnostics for the nested Gibbs and transfer arguments.

The two synthetic inputs are point masses. No distributional or large-size
conclusion follows from their comparison. All temperatures are q * log(2),
with q chosen to make every activity an integer.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod

M = 3
V = frozenset(range(2 * M))
MULTIPLIERS = (Q(0), Q(1, 5), Q(1), Q(2), Q(4), Q(8))
OUTER_Q = 300


def trim(w, threshold, degree):
    h = {e for e in w if w[e] <= threshold}
    bad = {v for v in V if sum(v in e for e in h) > degree}
    return {e for e in h if bad.isdisjoint(e)}, len(bad)


def average(p, values):
    return sum((values[e] for e in p), Q(0)) / M


def gibbs(matchings, b, q, d):
    """Compute the law by enumeration and bound the normalized entropy loss."""
    assert all(r >= 0 and (q * r).denominator == 1 for r in b.values())
    z = {e: 2 ** int(q * r) for e, r in b.items()}
    mass = {p: prod(z[e] for e in p) for p in matchings if p <= z.keys()}
    total = sum(mass.values())
    law = {p: Q(a, total) for p, a in mass.items()}
    marg = {e: sum(a for p, a in law.items() if e in p) for e in z}
    mean = sum(a * average(p, b) for p, a in law.items())
    best = max(average(p, b) for p in law)
    # d.bit_length() is ceil(log_2(d+1)).
    assert 0 <= q * (best - mean) <= 2 * d.bit_length()
    return z, law, marg, mean, best


def local(z, depth):
    """Depth-l probabilities with unit boundary, symmetrization and clipping."""
    neighbors = {v: {} for v in V}
    for (u, v), a in z.items():
        neighbors[u][v] = neighbors[v][u] = a

    @lru_cache(None)
    def free(u, vertices, level):
        if level == 0:
            return Q(1)
        rest = vertices - {u}
        return Q(1) / (1 + sum(a * free(v, rest, level - 1)
                               for v, a in neighbors[u].items() if v in rest))

    def oriented(u, v):
        return free(u, V, depth) * free(v, V - {u}, depth)

    return {e: (min(Q(1), a * oriented(*e)) + min(Q(1), a * oriented(*e[::-1]))) / 2
            for e, a in z.items()}


def check_graph(bip):
    cross = ((1, 2, 3), (4, 1, 2), (2, 4, 1))
    w = {(u, v): Q(cross[u][v-M] if u < M <= v else 2)
         for u, v in combinations(sorted(V), 2) if not bip or u < M <= v}
    all_p = [frozenset(p) for k in range(M + 1) for p in combinations(w, k)
             if len(set().union(*p)) == 2 * k]
    full = [p for p in all_p if len(p) == M]
    cost = {p: average(p, w) for p in all_p}
    s = min(full, key=cost.get)
    assert sum(cost[p] == cost[s] for p in full) == 1
    hard = {e: Q(e in s) for e in w}
    dist = {p: 1 - average(p, hard) for p in all_p}

    h, _ = trim(w, 2, 4)
    z, law, marg, _, _ = gibbs(all_p, {e: 2 - w[e] for e in h}, 1, 4)
    f = dict.fromkeys(w, Q(0))
    f.update(marg)
    x = 1 - average(s, f)
    missing = sum(a * (1 - Q(len(p), M)) for p, a in law.items())
    assert sum(f.values()) == M * (1 - missing)
    assert missing <= x == sum(a * dist[p] for p, a in law.items())
    assert x == missing + sum(a * Q(len(p - s), M) for p, a in law.items())
    for p in law:
        completion = min((r for r in full if p <= r), key=cost.get)
        assert dist[p] <= dist[completion] + Q(len(completion ^ p), M)
    errors = [average(p, f) - average(p, hard) for p in full]
    assert min(errors) == -x < 0 < max(errors) <= x

    # A bounded-depth estimate can violate the global mass bound. The
    # overlap comparison must use the exact inner law in that case.
    if not bip:
        estimate = sum(local(z, 2).values())
        assert estimate == Q(3067726, 831215) > M
        print(f"Depth two PASS  total={estimate} > {M}")
    g = dict.fromkeys(w, Q(0))
    g.update(local(z, 1))
    eta = max(abs(f[e] - g[e]) for e in w)
    assert eta > 0
    values, trim_losses = {}, 0
    for lam in MULTIPLIERS:
        def objective(p, marks):
            return cost[p] + lam * average(p, marks)

        def excess(marks):
            return min(objective(p, marks) for p in full) - cost[s]

        a, b = excess(hard), excess(f)
        assert abs(a - b) <= lam * x
        assert lam * (1 - x) - (lam - a) <= b <= lam * (1 - x)
        values[lam] = a, b
        for t, d in ((2, 4), (3, 2), (3, 4), (3, 5)):
            h, bad = trim(w, t, d)
            partial = min(objective(p, f) + t * (1 - Q(len(p), M)) for p in all_p)
            reward = {e: max(Q(0), t - w[e] - lam * f[e]) for e in w}
            raw = max(average(p, reward) for p in all_p
                      if all(w[e] <= t for e in p))
            assert partial == t - raw
            trimmed = max(average(p, reward) for p in all_p if p <= h)
            assert 0 <= raw - trimmed <= Q(t * bad, M)
            trim_losses += raw > trimmed

            # Use the depth-one proxy only here. All denominators divide OUTER_Q.
            proxy = {e: max(Q(0), t - w[e] - lam * g[e]) for e in h}
            activity, _, prob, mean, best = gibbs(all_p, proxy, OUTER_Q, d)
            assert abs(best - trimmed) <= lam * eta

            def root_mean(p):
                terms = (proxy[e] * p[e] for v in V for e in h if v in e)
                return sum(terms, Q(0)) / len(V)

            assert root_mean(prob) == mean
            approx = local(activity, 2)
            err = max((abs(approx[e] - prob[e]) for e in h), default=Q(0))
            local_value = t - root_mean(approx)
            assert abs(t - local_value - mean) <= d * t * err
            assert abs(local_value - partial) <= (
                Q(t * bad, M) + lam * eta + Q(2 * d.bit_length(), OUTER_Q) + d * t * err)
    assert trim_losses > 0
    c = min((cost[p] - cost[s]) / dist[p]**3 for p in full if p != s)
    print(f"{'K3,3' if bip else 'K6'} PASS  x={x}  missing={missing}  "
          f"strict_trim_losses={trim_losses}")
    return values, x, c


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks")
    bip, xb, c = check_graph(True)
    comp, xc, _ = check_graph(False)
    witnesses = 0
    for lam in MULTIPLIERS[1:]:
        a, b = bip[lam]
        loss = lam - a
        assert loss >= 0 and 27 * c * loss**2 <= 4 * lam**3
        # A common limit would remove the finite difference b - comp[lam][1].
        gap = b - comp[lam][1]
        assert lam * (xc - xb) <= loss + gap
        if lam == Q(1,5):
            assert (xb, xc, a, b, comp[lam][1], gap) == (
                Q(1,2), Q(28,41), Q(1,5), Q(1,10), Q(13,205), Q(3,82))
            assert gap == lam * (xc - xb)
            print(f"Finite comparison PASS  lambda={lam}  true_bip={a}  "
                  f"inner_bip={b}  inner_comp={comp[lam][1]}  gap={gap}")
        # At least once even the cubic loss allowance fails without this gap.
        witnesses += xc > xb and 27 * c * (xc - xb)**2 > 4 * lam
    assert witnesses > 0
    print(f"Transfer PASS  multipliers={len(MULTIPLIERS)-1}  "
          f"finite_gap_required={witnesses}")


if __name__ == "__main__":
    main()
