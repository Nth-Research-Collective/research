"""Two benchmarks with one anonymous slot and a common random wiring.

This tests the counting rule, not the asymptotic size conditions. We stop a
trace before any fresh draw with fewer than n/3 unused pairs. Labels 0 and 1
are the two pivots. Column 2 points to the hidden row X. A query of X uses
the column X in both states. Reset switches, but never observations.
"""

from collections import Counter, defaultdict
from itertools import permutations
from math import factorial


def check(n):
    pool = {3, 4, *range(6, n)}
    counts, closures = Counter(), Counter()
    leaves = defaultdict(Counter)
    starts = Counter()

    def record(misses, seen, tag):
        pairs = tuple(sorted(seen.items()))
        key = (misses, pairs, tag)
        counts[key] += 1
        return key

    def propose(stage, seen, history, actual):
        v = stage + 3
        if v == x or v in seen.values():  # spoiled: stop this path
            return
        misses = tuple(range(3, v + 1))
        key = record(misses, seen, history)
        starts[stage, history, actual, q[v] == v] += 1
        if stage:
            leaves[key][x] += 1

        # Exchange the outgoing arrows at the pivot and v. The second
        # assignment also exchanges columns at rows 3 and 5 before switching.
        arrow = list(range(n))
        if stage:
            arrow[3], arrow[5] = 5, 3
        arrow[v], arrow[stage] = stage, v
        trial = dict(seen)
        row = v
        rejected = False
        for t in range(1, (3 if stage else 4) + 1):
            col = arrow[row]
            symbol = -1 if col == x else col
            if symbol in trial:
                row = x if trial[symbol] == -1 else trial[symbol]
                assert row != v
                continue
            if 3 * (n - len(trial)) < n:
                break
            before = record(misses, trial, (history, 'draw', t, symbol))
            row = q[col]
            assert row != x
            trial[symbol] = row
            if row == v:
                closures[before] += 1
                record(misses, trial, (history, 'return', t))
                rejected = True
                if not stage:
                    propose(1, trial, ('reject', t), True)
                break
        if not stage:
            # The enlarged accepting branch does not retain trial queries.
            propose(1, seen, ('accept',), not rejected)

    for x in sorted(pool):
        for suffix in permutations(sorted(set(range(n)) - {0, 1, x})):
            q = (0, 1, x) + suffix
            propose(0, {0: 0, 1: 1, 2: -1}, (), True)

    for key, size in counts.items():
        misses, pairs, tag = key
        names = pool.difference(misses, dict(pairs).values())
        unused = n - len(pairs)
        assert size == len(names) * factorial(unused), (key, size)
        if 'draw' in tag:
            assert closures[key] * unused == size
            assert n * closures[key] <= 3 * size
        if key in leaves:
            assert leaves[key] == Counter({y: factorial(unused) for y in names})
    assert any(-1 in dict(pairs) and tag == ('reject', 4) for _, pairs, tag in leaves)
    # Negative control: true acceptance changes the next proposal's law.
    def fraction(actual):
        c = [sum(starts[1, ('accept',), a, hit] for a in actual) for hit in (False, True)]
        return c[1], sum(c)

    a, b = fraction((True,))
    c, d = fraction((False, True))
    assert c * (n - 3) == d and a * d != b * c and min(b, d) > 0
    print(f'n={n} records={len(counts)} returns={len(closures)} '
          f'fixed point at 4: actual={a}/{b}, unrestricted={c}/{d}')


if __name__ == '__main__':
    check(9)
    check(10)
