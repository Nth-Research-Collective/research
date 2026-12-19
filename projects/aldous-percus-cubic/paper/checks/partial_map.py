"""Exact small controls for the rectangular inverse and the hidden-root likelihood."""

from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def two_rows():
    # Original first row is retained. The second row is restored.
    for restored, shift in [((1, 6), 0), ((5, 1), 2)]:
        c = [(2, 5), restored]
        hole = [c[0][1], c[0][0]]
        rank = sorted(range(2), key=hole.__getitem__)
        d = [hole[k] - min(hole) for k in rank]
        assert d == [0, 3]
        scores = [[row[k] + d[j] for j, k in enumerate(rank)] for row in c]
        u = list(map(min, scores))
        assert scores[0] == [u[0], u[0]]
        root = scores[1].index(u[1])
        chord = 1 - root
        assert max(0, d[chord] - u[1]) == shift
        assert c[1][rank[chord]] - max(0, u[1] - d[chord]) > 0
        totals = {(i, j): c[0][rank[i]] + c[1][rank[j]] for i, j in permutations(range(2))}
        assert totals[chord, root] == min(totals.values()) == sum(u) - sum(d)
        assert totals[root, chord] - totals[chord, root] == scores[1][chord] - u[1]


def reaches(arrows, j):
    for v in range(len(arrows)):
        for _ in arrows:
            if v == j:
                break
            v = arrows[v]
        else:
            return False
    return True


def det(rows):
    if not rows:
        return F(1)
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]))


def contract(partial, p, j):
    terminals = {v for v, w in enumerate(partial) if w < 0} | {j}
    basin = {t: [] for t in terminals}
    for v in range(len(p)):
        t = v
        for _ in p:
            if t in terminals:
                basin[t].append(v)
                break
            t = partial[t]
        else:
            return F(0)
    rest = sorted(terminals - {j})
    return det([[int(i == k) - sum(p[i][v] for v in basin[k]) for k in rest] for i in rest])


def test(n):
    # beta[i+1]/beta[i] = exp(-(i+1)g[i]), with zero-based array indices.
    nodes = range(n)
    beta = [F(n-i, n) for i in nodes]
    a = [sum((beta[k] - (beta[k+1] if k+1 < n else 0)) / (k+1)
             for k in range(i, n)) for i in nodes]
    p = [[a[max(i, v)] / beta[i] for v in nodes] for i in nodes]
    assert sum(a) == 1 and all(sum(row) == 1 for row in p)
    peak = [max(col) for col in zip(*p)]
    assert peak == [a[i] / beta[i] for i in nodes]
    # Directly enumerate full maps, then marginalize onto every partial table.
    mass = {}
    for arrows in product(nodes, repeat=n):
        prob = prod(p[i][v] for i, v in enumerate(arrows))
        hits = [prob if reaches(arrows, j) else F(0) for j in nodes]
        for record in product(*[(-1, v) for v in arrows]):
            row = mass.setdefault(record, [F(0)] * n)
            for j, w in enumerate(hits):
                row[j] += w
    q = mass[(-1,) * n]
    assert q == [b/n for b in beta]
    # A global acceptance test would corrupt the root law.
    assert a[0] * q[0] != a[0] * sum(x*y for x, y in zip(a, q))
    total = F(0)
    for record, row in mass.items():
        seen = {u for i, v in enumerate(record) if v >= 0 for u in (i, v)}
        base = prod(p[i][v] for i, v in enumerate(record) if v >= 0)
        cond = [contract(record, p, j) for j in nodes]
        assert row == [base * x for x in cond]
        z = n * sum(x*y for x, y in zip(peak, cond))
        true = sum(a[j] * row[j] / q[j] for j in nodes)
        assert z * base == true
        assert z <= 12*n*(sum(x*x for x in peak) + sum(peak[v] for v in seen)**2)
        if -1 not in record:
            total += true
    assert total == 1 and len(mass) == (n+1)**n
    # A self-loop at the first source is possible only at the hidden root.
    assert mass[(0,) + (-1,)*(n-1)] == [p[0][0]*q[0]] + [0]*(n-1)
    assert not any(mass[tuple(nodes)])
    print(f'n={n}: {len(mass)} records, {n*len(mass)} root tests, exact mass {total}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    two_rows()
    for size in (2, 3, 4):
        test(size)
