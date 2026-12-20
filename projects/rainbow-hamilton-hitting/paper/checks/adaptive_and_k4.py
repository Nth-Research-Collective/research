#!/usr/bin/env python3
"""Independent finite controls for Rainbow Hamilton Cycles at the Hitting Time.
Run python3 -I adaptive_and_k4.py with Python 3.9+. No inputs or packages.
All assertions concern finite computations, not asymptotic estimates.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions (do not run with -O).")


def constants():
    # 8/3 < e < 8/3 + (1/24)/(1-1/5). Bound logs by integer powers.
    lo = sum(F(1, factorial(i)) for i in range(4))
    hi = lo + F(1, 24) / (1 - F(1, 5))
    assert lo == F(8, 3) and hi == F(87, 32)
    eps = F(1, 10000)
    for m, c, rate in [(48, 9, 479), (49, 9, 489), (98, 10, 978)]:
        mu = F(m, 100)
        assert lo**c > mu / eps
        assert mu - eps * (1 + c) >= F(rate, 1000)
    assert (F(10) / F(105, 100)) ** 5 > hi**11  # log(10/1.05)>11/5
    assert 10 * (F(11, 5) - 1) == 12
    assert 15**3 > hi**8  # log(15)>8/3
    assert 30 * F(48, 100) * (F(8, 3) - 1) == 24
    assert F(95, 100) * 48 / 8 == F(57, 10)
    assert hi < 4 and 1 / lo < F(1, 2)  # 2 exp(1/e) < 4
    assert 2 / (eps / 800) ** 3 == 1024 * 10**18
    assert sorted((1, 3)) != [2, 2] and 1 + 3 == 2 + 2 and 1 * 3 < 2 * 2
    print("PASS  strict rational exponent bounds, star constant and averaging correction")


def negative_control():
    # Recompute the h=2 record by ordered draws, without assigning
    # a factor M! to each support. Test the two different cycle predicates.
    box = tuple(product((2, 3), (1, 3), (2, 3)))
    outside = ((0, 1, 0), (1, 2, 1), (1, 2, 2), (1, 3, 1), (2, 2, 1))
    masses = Counter()
    for draws in product(box, repeat=4):
        if len(set(draws)) < 4:
            continue
        t, h, c = (Counter(col) for col in zip(*(outside + draws)))
        centers = (
            {v for v in range(4) if min(t[v], h[v]) < 2},
            {a for a in range(5) if c[a] < 2},
        )
        if centers == ({0}, {0, 4}):
            masses[tuple(sorted(draws))] += 1
    assert len(masses) == 36 and set(masses.values()) == {24}
    no_pair = [
        s
        for s in masses
        if all(sum(i == j for i, j in zip(x, y)) < 2 for x, y in combinations(s, 2))
    ]
    no_loop = [s for s in masses if all(x != y for x, y, _ in s)]
    assert len(no_pair) == 2 and len(no_loop) == 4
    assert set(no_pair).isdisjoint(no_loop)
    print("PASS  h=2 record: 36 supports x 24 orders; 2 pair-free, 4 loop-free, 0 both")
    print("      pair-free support with a loop:", no_pair[0])


def adaptive(q):
    # n=4, h=1. Four early points drawn with replacement, then one fixed late
    # point per color a in increasing order, from a mod 4 to (a+1) mod 4.
    # Restrict to three early colors and either no vertex center, or one with
    # one early nonloop incidence. First late missing color supplies the fourth
    # color. In the latter case require it to complete the path through v.
    box = tuple(product(range(4), range(4), range(q)))
    records = defaultdict(Counter)
    for draws in combinations_with_replacement(box, 4):
        t, h, c = map(set, zip(*draws))
        if len(c) != 3 or len(t & h) < 3:
            continue
        centers = set(range(4)) - (t & h)
        missing = tuple(sorted(set(range(q)) - c))
        a = missing[0]
        i, j = a % 4, (a + 1) % 4
        if centers:
            (v,) = centers
            if v not in (i, j):
                continue
            at = [e for e in draws if v in e[:2]]
            if len(at) != 1 or at[0][0] == at[0][1]:
                continue
            x, y, b = at[0]
            other, end = x + y - v, i + j - v
            if other == end:
                continue
            path = (min(other, end), v, max(other, end))
            used = (b,)
        else:
            path = (min(i, j), max(i, j))
            used = ()
        R = (
            tuple(sorted(set(range(4)) - set(path[:-1]))),
            tuple(sorted(set(range(4)) - set(path[1:]))),
            tuple(sorted(c - set(used))),
        )
        inside = tuple(e for e in draws if all(e[d] in R[d] for d in range(3)))
        if len(set(inside)) < len(inside):
            continue
        out = tuple(e for e in draws if e not in inside)
        ways = factorial(4) // prod(factorial(w) for w in Counter(draws).values())
        key = tuple(sorted(centers)), missing, path, R, out, len(inside)
        records[key][inside] += ways
    for f in [1, 2]:
        stats = Counter()
        for (centers, missing, path, R, out, m), mass in records.items():
            if len(path) != f + 1:
                continue
            required = [
                (d, v) for d in range(3) for v in R[d] if not any(e[d] == v for e in out)
            ]
            predicted = {
                s
                for s in combinations(product(*R), m)
                if all(any(e[d] == v for e in s) for d, v in required)
            }
            assert set(mass) == predicted
            assert len(set(mass.values())) == 1
            stats["records"] += 1
            stats["supports"] += len(mass)
            stats["nontrivial"] += len(mass) > 1
            if f == 2:
                v = centers[0]
                (early,) = (e for e in out if v in e[:2])
                stats["reversed"] += early[:2] not in tuple(zip(path, path[1:]))
        assert stats["nontrivial"] and (f == 1 or stats["reversed"])
        print("PASS  adaptive q=%d f=%d" % (q, f), dict(stats))


def partitions(seq=()):
    # Restricted-growth words encode all equality patterns of six colors.
    if len(seq) == 6:
        yield seq
    else:
        for c in range(2 + max(seq, default=-1)):
            yield from partitions(seq + (c,))


def k4():
    # Exact stopped-process enumeration. Delay the (q)_k weights until the end.
    edges = tuple(combinations(range(4), 2))
    cycles = [set(edges) - {x, y} for x, y in combinations(edges, 2) if not set(x) & set(y)]
    patterns = list(partitions())
    assert len(patterns) == 203 and len(cycles) == 3
    table = Counter()
    for order in permutations(edges):
        idx = [[order.index(e) for e in cycle] for cycle in cycles]
        t2 = min(
            j
            for j in range(7)
            if min(sum(v in e for e in order[:j]) for v in range(4)) >= 2
        )
        assert t2 == min(max(z) + 1 for z in idx)
        for c in patterns:
            k = 1 + max(c)
            tc = c.index(3) + 1 if k >= 4 else 7  # infinity encoded by 7
            tau = max(tc, t2)
            arrivals = [max(z) + 1 for z in idx if len({c[i] for i in z}) == 4]
            trh = min(arrivals, default=7)
            assert trh >= tau
            table[k, tau, trh, sum(t <= tau for t in arrivals)] += 1
    assert sum(table.values()) == 720 * 203
    for q in (4, 5, 6, 10**20):
        good = finite = total = 0
        for (k, tau, trh, count), mult in table.items():
            w = mult * prod(q - i for i in range(k))
            total += w
            finite += w * (tau <= 6)
            good += w * (trh == tau <= 6)
            assert (count > 0) == (trh == tau <= 6)
        assert total == 720 * q**6 and 0 < good < finite < total
        print(
            "PASS  K4 q=%d joint finite success=%s, given finite time=%s"
            % (q, F(good, total), F(good, finite))
        )


def k5():
    # Reconstruct the actual graph behind the three binary pairs.
    U = [(2, 3), (0, 4), (2, 4), (0, 3), (0, 2)]
    fixed = {(0, 1): 2, (1, 2): 3, (3, 4): 4, (1, 4): 3}
    eligible = []
    for p in permutations((1, 2, 3, 4)):
        if p[0] > p[-1]:
            continue
        cyc = {tuple(sorted(e)) for e in zip((0,) + p, p + (0,))}
        if not cyc.issubset(set(U) | set(fixed)):
            continue
        known = [fixed[e] for e in cyc if e in fixed]
        if len(known) != len(set(known)) or len(known) < 3:
            continue
        eligible.append(tuple(j for j, e in enumerate(U) if e in cyc))
    assert sorted(eligible) == [(0, 1), (0, 4), (2, 3)]
    print("PASS  K5 minus {1,3}: unresolved pairs", sorted(eligible))


if __name__ == "__main__":
    constants()
    negative_control()
    for palette in (4, 5):
        adaptive(palette)
    k4()
    k5()
