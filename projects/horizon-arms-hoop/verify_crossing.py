#!/usr/bin/env python3
"""Check of Lemma "crossing" (order of crossings and lengths of the intermediate paths), standard library only.
A layer, cut along the spoke S*, is a chain Q_1..Q_m (m = 2,3).  mu* and nu* are complementary arcs of its boundary.
Part 1: every admissible order keeps the path one arc, and each path between the first and the last one has two spoke segments.
Part 2: the lengths claimed in the lemma, tested on all integer data in a small box."""
from itertools import product
def orders(m, i, j):
    """all orders in which the crossed set is a block that starts in i..j and leaves [i,j] only through crossed ends"""
    out = []
    def go(seq):
        if len(seq) == m: out.append(tuple(seq)); return
        for q in {min(seq) - 1, max(seq) + 1}:
            if 1 <= q <= m: go(seq + [q])
    for q in range(i, j + 1): go([q])
    return out
def cyc(q, m, i, j, c):
    if q == i == j: outer = [("n", q, 0), ("mu", q), ("n", q, 1)]
    elif q == i: outer = [("n", q, 0), ("mu", q)]
    elif q == j: outer = [("mu", q), ("n", q, 1)]
    elif i < q < j: outer = [("mu", q)]
    else: outer = [("n", q, 0)]
    return [("s", q - 1)] + outer + [("s", q)] + ([("c", q)] if c else [])
ok, n1 = True, 0
for c in (True, False):                                  # False: last layer, the inner curve is the point y
    for m in (2, 3):
        for i in range(1, m + 1):
            for j in range(i, m + 1):
                for od in orders(m, i, j):
                    st = {q: 0 for q in range(0, m + 2)}
                    def inp(e):
                        if e[0] == "mu": return not st[e[1]]
                        if e[0] == "s": return st[e[1]] != st[e[1] + 1]
                        return bool(st[e[1]])
                    for n, q in enumerate(od):
                        bd = cyc(q, m, i, j, c); pat = [inp(e) for e in bd]
                        ok &= sum(pat[k] != pat[k - 1] for k in range(len(pat))) == 2; n1 += 1
                        st[q] = 1
                        ok &= sum(st[l] != st[l + 1] for l in range(m + 1)) == 2
print("part 1:", n1, "crossings", "PASS" if ok else "FAIL")
ok2, n2 = True, 0
def mids(od, x, y):
    s, out = set(), []
    for q in od[:-1]:
        s.add(q); out.append(sum(y[a - 1] if a in s else x[a - 1] for a in range(1, len(x) + 1)))
    return out
for m in (2, 3):                                         # layers k >= 1: first cross the piece with the largest share of c_k
    for v in product(range(4), repeat=2 * m):
        x, y = v[:m], v[m:]; q = max(range(m), key=lambda a: x[a]) + 1
        for od in orders(m, 1, m):
            if od[0] == q: ok2 &= all(3 * L <= 2 * sum(x) + 3 * sum(y) for L in mids(od, x, y)); n2 += 1
for v in product(range(6), repeat=4):                    # k = 0, m = 2, one foot on each arc
    x, y = v[:2], v[2:]; ok2 &= min(max(mids(o, x, y)) for o in ((1, 2), (2, 1))) <= max(sum(x), sum(y)); n2 += 1
for v in product(range(5), repeat=5):                    # k = 0, m = 3, f* on nu and two feet on mu: nu_2 = 0
    x, y = v[:3], (v[3], 0, v[4]); ok2 &= min(max(mids(o, x, y)) for o in ((2, 1, 3), (2, 3, 1))) <= max(sum(x), sum(y)); n2 += 1
for m in (2, 3):                                         # k = 0, mu inside one piece Q_i, crossed first
    for i in range(1, m + 1):
        for v in product(range(4), repeat=m + 1):
            x = tuple(v[m] if a == i else 0 for a in range(1, m + 1)); y = v[:m]
            for o in orders(m, i, i): ok2 &= all(L <= sum(y) for L in mids(o, x, y)); n2 += 1
print("part 2:", n2, "length tests", "PASS" if ok2 else "FAIL")
raise SystemExit(0 if ok and ok2 else 1)
