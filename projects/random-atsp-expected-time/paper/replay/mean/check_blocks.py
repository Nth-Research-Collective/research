"""Finite checks of cycle-block pinning and the deferred permutation.

No packages, inputs or randomness beyond the listed fixed seed. All costs
are integers. Assignment subroutines and ranked lists use exhaustive
enumeration at these small sizes. These checks do not test tail bounds.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from heapq import heappush, heappop
from itertools import count, permutations, product
from math import factorial, comb
from random import Random


def cycles(p):
    unseen = set(p)
    out = []
    while unseen:
        a = min(unseen)
        s = []
        while a in unseen:
            unseen.remove(a)
            s.append(a)
            a = p[a]
        out.append(tuple(sorted(s)))
    return sorted(out, key=lambda z: (len(z), z))


def closed(partial):
    for v in partial:
        seen = set()
        while v in partial:
            if v in seen:
                return True
            seen.add(v)
            v = partial[v]
    return False


def quotient(label, pinned):
    """Direct contraction, returning None precisely on a closed cycle."""
    paths = {i: label[c] for i, c in pinned.items()}
    if closed(paths):
        return None
    out = {}
    taken = set(pinned.values())
    for c, x in enumerate(label):
        if c not in taken:
            while x in paths:
                x = paths[x]
            out[c] = x
    assert sorted(out.values()) == sorted(set(label) - set(pinned))
    return out


def transport(columns, exposed, new):
    """Only the images of the old matching columns on S are revealed."""
    inside = {i: exposed[c] for i, c in new.items() if c in exposed}
    if closed(inside):
        return None
    trans = {}
    for c in sorted(set(columns) - set(new.values())):
        v = c
        while v in exposed:
            v = new[exposed[v]]
        trans[c] = v
    assert sorted(trans.values()) == sorted(set(columns) - set(exposed))
    return trans


def oracle(matrix):
    @lru_cache(maxsize=None)
    def ordered(rows, columns):
        return tuple(sorted((sum(matrix[i][j] for i, j in zip(rows, a)), a)
                            for a in permutations(columns)))
    return ordered


def solve(matrix, stop, stats):
    n = len(matrix)
    label = tuple(range(n))
    aps = oracle(matrix)
    queue = []
    serial = count()

    def push(pin, rank=-1):
        q = quotient(label, pin)
        assert q is not None
        rows = tuple(sorted(q.values()))
        options = aps(rows, tuple(sorted(q)))
        if rank >= len(options):
            return
        cost, cols = options[max(0, rank)]
        key = cost + sum(matrix[i][j] for i, j in pin.items())
        heappush(queue, (key, next(serial), rank, pin, q, rows, cols))

    push({})
    while queue:
        key, _, rank, pin, q, rows, cols = heappop(queue)
        groups = cycles(dict(zip(rows, map(q.__getitem__, cols))))
        ans = dict(pin)
        ans.update(zip(rows, cols))
        assert len(groups) == len(cycles(ans))
        if len(groups) == 1:
            stats["ranked_wins" if rank >= 0 else "wins"] += 1
            return key, tuple(ans[i] for i in range(n))
        block = groups[0]
        if rank >= 0 or len(block) > stop:
            stats["ranked"] += 1
            push(pin, max(rank, 0) + 1)
            continue
        stats["splits"] += 1
        if len(block) >= 2:
            stats["nonsingleton_splits"] += 1
        for chosen in permutations(sorted(q), len(block)):
            child = dict(pin)
            child.update(zip(block, chosen))
            if quotient(label, child) is not None:
                push(child)
    raise AssertionError("missing tour")


def check_solvers():
    stats = Counter()
    rng = Random(20261218)
    for n in range(2, 8):
        if n <= 4:
            cases = product((0, 1), repeat=n * (n - 1))
        else:
            cases = [tuple(rng.randrange(1000) for _ in range(n * (n - 1)))
                     for _ in range(12)]
        for trial, data in enumerate(cases):
            take = iter(data)
            costs = [[next(take) if i != j else (0 if trial % 2 else 2000) for j in range(n)]
                     for i in range(n)]
            optimum = min(sum(costs[x][y] for x, y in zip((0,) + a, a + (0,)))
                          for a in permutations(range(1, n)))
            stats["matrices"] += 1
            for stop in (0, 1, 2, n):
                value, tour = solve(costs, stop, stats)
                assert value == optimum == sum(costs[i][j] for i, j in enumerate(tour))
                assert sorted(tour) == list(range(n))
                assert len(cycles(dict(enumerate(tour)))) == 1
                stats["calls"] += 1
    assert stats["ranked_wins"] > 0 and stats["nonsingleton_splits"] > 0
    print("PASS block solver", " ".join(f"{k}={stats[k]}" for k in sorted(stats)))


def check_exposures():
    stats = Counter()
    for n in range(2, 6):
        # No two partial matchings have equal cost. Column order is held
        # fixed as we range over every possible labelling by city names.
        matrix = [[1 << (i * n + j) for j in range(n)] for i in range(n)]
        oracle_here = oracle(matrix)
        relaxed = defaultdict(Counter)
        actual = defaultdict(Counter)
        specified = Counter()
        shortest = Counter()

        def visit(labels, pin, q, hist, real):
            stats["states"] += 1
            rows = tuple(sorted(q.values()))
            columns = tuple(sorted(q))
            ap = dict(zip(rows, oracle_here(rows, columns)[0][1]))
            key = tuple(q[c] for c in columns)
            relaxed[hist][key] += 1
            if real:
                actual[hist][key] += 1
            groups = cycles({i: q[c] for i, c in ap.items()})
            if len(groups) == 1:
                return
            for block in groups:
                specified[hist, block] += 1
                nxt_real = real and block == groups[0]
                if nxt_real:
                    shortest[hist, block] += 1
                exposed = {ap[i]: q[ap[i]] for i in block}
                assert sorted(exposed.values()) == list(block)
                for a in permutations(columns, len(block)):
                    new = dict(zip(block, a))
                    child = dict(pin)
                    child.update(new)
                    direct = quotient(labels, child)
                    tr = transport(columns, exposed, new)
                    assert (direct is None) == (tr is None)
                    stats["updates"] += 1
                    if tr is None:
                        stats["closed"] += 1
                        continue
                    assert direct == {c: q[v] for c, v in tr.items()}
                    if set(exposed) != set(a):
                        stats["different_columns"] += 1
                    visit(labels, child, direct, hist + ((block, a),), nxt_real)

        for label in permutations(range(n)):
            visit(label, {}, quotient(label, {}), (), True)
            stats["labellings"] += 1

        def denominator(hist):
            m = n
            value = 1
            for block, _ in hist:
                b = len(block)
                value *= b * comb(m, b)
                m -= b
            return value, m

        for hist, table in relaxed.items():
            factor, left = denominator(hist)
            assert len(table) == factorial(left) and len(set(table.values())) == 1
            assert factor * sum(table.values()) <= factorial(n)
            stats["uniform_fibers"] += 1
            stats["depth"] = max(stats["depth"], len(hist))
        for hist, table in actual.items():
            factor, left = denominator(hist)
            assert factor * sum(table.values()) <= factorial(n)
            if len(table) != factorial(left) or len(set(table.values())) > 1:
                stats["shortest_bias"] += 1
        for (hist, block), num in specified.items():
            factor, left = denominator(hist)
            nex = len(block) * comb(left, len(block))
            assert num * nex == sum(relaxed[hist].values())
            assert shortest[hist, block] <= num
            assert num * nex * factor <= factorial(n)
            stats["row_block_bound"] += 1
    assert stats["shortest_bias"] and stats["different_columns"] and stats["depth"] >= 3
    print("PASS block exposure", " ".join(f"{k}={stats[k]}" for k in sorted(stats)))


if __name__ == "__main__":
    check_solvers()
    check_exposures()
