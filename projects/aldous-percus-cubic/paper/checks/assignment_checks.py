#!/usr/bin/env python3
"""Exact finite checks for the assignment tree and the chord count.

The tests enumerate every permutation for each specified integer matrix.
They check deterministic identities only. No probabilistic conclusion is
inferred from these instances or from the finite sizes tested here.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, perm


def matrices(n):
    """All 2-by-2 cost orders, all 3-by-3 binary masks, 8 other cases per size."""
    m = n * n
    if n == 2:
        data = permutations(range(m))
    elif n == 3:
        data = product(range(2), repeat=m)
    else:
        def example(seed):
            x = seed
            for _ in range(m):
                x = 48271 * x % 2147483647
                yield x % 31
        data = (tuple(example(s)) for s in range(1, 9))
    for sample, high in enumerate(data):
        # Distinct subsets have distinct costs, by their residues modulo 2**m.
        entries = [((1 + h) << m) + (1 << k) for k, h in enumerate(high)]
        yield [entries[i:i+n] for i in range(0, m, n)], sample % n


def check_count(n, anc, chords, assignments):
    """Compare unordered sets, ordered head lists and the relaxed upper bound.

    Index by chord count j and minimum support k. The exact ordered count
    allows repeated heads, but each distinct head needs distinct sources.
    """
    vertices = range(n)
    incoming = [{x for x, y in chords if y == h} for h in vertices]
    tested = 0
    for j in range(1, n + 1):
        sets = Counter()
        ordered = Counter()
        relaxed = Counter()
        for subset in combinations(chords, j):
            tested += 1
            union = set().union(*(anc[h] for x, h in subset))
            if all(x in union for x, h in subset):
                sets[len(union)] += 1
        for heads in product(vertices, repeat=j):
            union = set().union(*(anc[h] for h in heads))
            ways = 1
            for h, count in Counter(heads).items():
                ways *= perm(len(incoming[h] & union), count)
            ordered[len(union)] += ways
            relaxed[len(union)] += len(union)**j
        actual = eligible = exact = upper = 0
        for k in reversed(range(1, n + 1)):
            actual += assignments[j, k]
            eligible += sets[k]
            exact += ordered[k]
            upper += relaxed[k]
            assert actual <= eligible
            assert eligible * factorial(j) == exact <= upper
    return tested


def check_matrix(c, rho):
    n = len(c)
    vertices = range(n)
    full = {}
    holes = [None] * n
    for p in permutations(vertices):
        cost = sum(c[i][p[i]] for i in vertices)
        full[p] = cost
        j = p[rho]
        value = cost - c[rho][j]
        if holes[j] is None or value < holes[j][0]:
            holes[j] = (value, p)
    assert len(set(full.values())) == factorial(n)
    optimum = min(full, key=full.get)
    best = full[optimum]
    baseline = min(a for a, p in holes)
    d = [a - baseline for a, p in holes]
    assert len(set(d)) == n and min(d) == 0
    u = [min(c[i][j] + d[j] for j in vertices) for i in vertices]
    slack = [[c[i][j] + d[j] - u[i] for j in vertices] for i in vertices]
    assert sum(u) - sum(d) == best
    root = optimum[rho]
    owner = [optimum.index(x) for x in vertices]
    parent = {}
    tree = [[] for _ in vertices]
    for i in vertices:
        x = optimum[i]
        ends = {j for j in vertices if slack[i][j] == 0}
        assert x in ends and len(ends) == (1 if i == rho else 2)
        if i != rho:
            y, = ends - {x}
            parent[x] = y
            tree[x].append((y, i))
            tree[y].append((x, i))

    # Reorient toward every possible free column and recover the actual
    # minimum rectangular assignment (with rho mapped to the free column).
    for hole in vertices:
        p = [None] * n
        p[rho] = hole
        seen = {hole}
        stack = [hole]
        while stack:
            x = stack.pop()
            for y, i in tree[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
                    p[i] = y
        assert len(seen) == n and tuple(p) == holes[hole][1]

    anc = []
    for start in vertices:
        path = {start}
        x = start
        while x != root:
            x = parent[x]
            assert x not in path
            path.add(x)
        anc.append(path)
    chords = [(x, y) for x in vertices for y in vertices if slack[owner[x]][y]]
    assert len(chords) == (n - 1)**2
    signatures = set()
    assignments = Counter()
    cycles = 0
    for p, value in full.items():
        dest = [p[owner[x]] for x in vertices]
        moved = {x for x in vertices if dest[x] != x}
        sig = frozenset((x, dest[x]) for x in moved if slack[owner[x]][dest[x]])
        assert sig not in signatures
        signatures.add(sig)
        assert value - best == sum(slack[owner[x]][y] for x, y in sig)
        assert moved <= set().union(*(anc[y] for x, y in sig))
        assignments[len(sig), len(moved)] += 1
        while moved:
            cycles += 1
            start = x = min(moved)
            diff = price = 0
            while True:
                moved.remove(x)
                i, y = owner[x], dest[x]
                diff += c[i][y] - c[i][x]
                if (x, y) in sig:
                    price += slack[i][y]
                else:
                    assert parent[x] == y
                x = y
                if x == start:
                    break
            assert diff == price > 0
    subsets = check_count(n, anc, chords, assignments) if n <= 5 else 0
    return len(full), cycles, subsets


def main():
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Disable optimized mode.")
    cases = matchings = cycles = sets = 0
    for n in range(2, 8):
        for c, rho in matrices(n):
            a, b, s = check_matrix(c, rho)
            cases += 1
            matchings += a
            cycles += b
            sets += s
    print(f"PASS  Free-column trees, n=2..7: {cases} matrices, {matchings} assignments")
    print(f"PASS  Slack and ancestor identities: {cycles} nontrivial cycles")
    print(f"PASS  Chord-count inequality, n=2..5: {sets} subsets, all support thresholds")


if __name__ == "__main__":
    main()
