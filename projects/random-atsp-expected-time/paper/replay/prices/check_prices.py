"""Checks of the new weighted count on exact, finite 4 by 4 examples.
No scaling claim is inferred from the finite inequalities.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial
from fractions import Fraction as Q
import random


def run(seed):
    rng = random.Random(seed)
    n = 4
    root = tuple(range(n))
    prices = {(i, j): rng.randrange(1, 77) for i in root for j in root}

    @lru_cache(None)
    def solve(rows, cols):
        return min((sum(prices[i, j] for i, j in zip(rows, c)), c)
                   for c in permutations(cols))

    def remove(S, i):
        return tuple(k for k in S if k != i)

    hits = descents = positive = 0

    def compare(rows, cols, changed, profile, marks, wirings):
        nonlocal hits, descents, positive
        if not profile:
            assert len(wirings) == len(set(wirings))
            return Q(len(wirings), factorial(len(rows))), Q(1)
        m, B = len(rows), profile[0]
        opt, assignment = solve(rows, cols)
        M = dict(zip(rows, assignment))
        total_weight = direct = upper = Q(0)
        price_tail = []
        for i, j in product(rows, cols):
            if j == M[i] or (marks[0] and i not in changed):
                continue
            rr, cc = remove(rows, i), remove(cols, j)
            val, child = solve(rr, cc)
            new_changes = {x for x, col in zip(rr, child) if M[x] != col}
            y = Q(n*B*(prices[i, j]+val-opt), 77)
            assert y >= 0
            weight = (1+y)**(-4)
            total_weight += weight
            price_tail.append(y)
            # Group by the selected length and contract the pinned arc.
            # Even dropping shortestness each old wiring has a unique forward
            # image, and a fixed length permits at most one inverse.
            groups = [[] for _ in range(B)]
            for wire in wirings:
                q = dict(zip(cols, wire))
                cycle = [i]
                while q[M[cycle[-1]]] != i:
                    cycle.append(q[M[cycle[-1]]])
                if q[j] in cycle or len(cycle) > B:
                    continue
                q[cols[wire.index(i)]] = q[j]
                groups[len(cycle)-1].append(tuple(q[c] for c in cc))
            for group in groups:
                if not group:
                    continue
                descents += 1
                assert len(group) == len(set(group))
                hits += int(i in changed)
                a, _ = compare(rr, cc, changed | new_changes,
                               profile[1:], marks[1:], group)
                direct += weight*a/m
            _, child_bound = compare(rr, cc, changed | new_changes,
                                     profile[1:], marks[1:], [])
            upper += Q(B, m)*weight*child_bound
        # Integrate 4 F(x) (1+x)^(-5) exactly between distinct prices.
        integral = Q(0)
        levels = sorted(set(price_tail))
        for k, x in enumerate(levels):
            nxt = (1+levels[k+1])**(-4) if k+1 < len(levels) else 0
            integral += sum(z <= x for z in price_tail)*((1+x)**(-4)-nxt)
        assert integral == total_weight
        assert direct <= upper
        positive += int(direct > 0)
        return direct, upper

    tests = 0
    for profile in combinations_with_replacement((1, 2, 4), 2):
        for marks in ((0, 0), (0, 1)):
            compare(root, root, set(), profile, marks, list(permutations(root)))
            tests += 1
    return tests, descents, hits, positive


if __name__ == "__main__":
    res = [run(i) for i in range(8)]
    counts = tuple(map(sum, zip(*res)))
    assert min(counts) > 0
    print("PASS price profiles, descents, changed-row descents, positive counts", counts)

