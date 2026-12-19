#!/usr/bin/env python3
"""Exact finite checks of the two identities used for the limiting curve.

All edge activities, costs, probabilities and target disagreements are rational.
The tests illustrate identities. They do not test asymptotic convergence.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product


def graph(n, bipartite):
    vertices = tuple(range(n))
    edges = tuple((u, v) for u, v in combinations(vertices, 2)
                  if not bipartite or u < n // 2 <= v)
    matchings = []
    # Enumerate subsets independently of the vertex-deletion recursion.
    for k in range(n // 2 + 1):
        for subset in combinations(edges, k):
            if len({v for e in subset for v in e}) == 2 * k:
                matchings.append(frozenset(subset))
    return vertices, edges, matchings


def gibbs(vertices, edges, matchings):
    for z in (Q(0), Q(1, 7), Q(1), Q(7, 3)):
        activity = {e: z * Q(7 + (11 * j + 3) % 23, 7)
                    for j, e in enumerate(edges)}
        total = Q(0)
        included = {e: Q(0) for e in edges}
        free = {u: Q(0) for u in vertices}
        for matching in matchings:
            mass = Q(1)
            for e in matching:
                mass *= activity[e]
            total += mass
            for e in matching:
                included[e] += mass
            for u in set(vertices).difference(*matching):
                free[u] += mass

        @lru_cache(None)
        def unmatched(u, remaining):
            rest = remaining - {u}
            denominator = Q(1)
            for v in rest:
                e = (min(u, v), max(u, v))
                if e in activity:
                    denominator += activity[e] * unmatched(v, rest)
            return 1 / denominator

        full = frozenset(vertices)
        for u in vertices:
            assert unmatched(u, full) == free[u] / total
        for e in edges:
            for u, v in (e, e[::-1]):
                marginal = activity[e] * unmatched(u, full) * unmatched(v, full - {u})
                assert marginal == included[e] / total
        assert 2 * sum(included.values()) + sum(free.values()) == len(vertices) * total
    return 4 * len(vertices), 8 * len(edges)


def state(edges, perfect, seed):
    # A binary perturbation below one makes every subset cost distinct.
    costs = {e: Q((j * j + 13 * seed * j + 5 * seed) % 29) + Q(1 << j, 1 << len(edges))
             for j, e in enumerate(edges)}
    totals = {p: sum(costs[e] for e in p) / len(p) for p in perfect}
    optimum = min(totals, key=totals.get)
    return [(Q(len(p - optimum), len(p)), value - totals[optimum])
            for p, value in totals.items()]


def duality(edges, perfect):
    # Two observed environments. A pure policy chooses one perfect matching
    # in each. For identical expected disagreement retain only the lowest cost.
    a, b = (state(edges, perfect, seed) for seed in (2, 7))
    p = Q(2, 5)
    policies = {}
    for (x, y), (u, v) in product(a, b):
        d, c = p * x + (1 - p) * u, p * y + (1 - p) * v
        policies[d] = min(policies.get(d, c), c)
    points = sorted(policies.items())
    assert points[0] == (0, 0) and points[-1][0] == 1

    # Independent dual evaluation. The minimum of each state's lines
    # y - q*x changes slope only at a pairwise intersection.
    breakpoints = {Q(0)}
    for lines in (a, b):
        for (x, y), (u, v) in combinations(lines, 2):
            if u != x:
                crossing = (v - y) / (u - x)
                if crossing >= 0:
                    breakpoints.add(crossing)
    envelope = [(q, p * min(y - q * x for x, y in a)
                 + (1 - p) * min(v - q * u for u, v in b))
                for q in breakpoints]
    targets = {Q(j, 12) for j in range(13)} | set(policies)
    strict = 0
    for target in targets:
        best_pure = min(y for x, y in points if x >= target)
        primal = best_pure
        # One expected-disagreement constraint gives at most two policies
        # at a vertex of the feasible probability simplex.
        for (x, y), (u, v) in combinations(points, 2):
            if x < target < u:
                primal = min(primal, y + (v - y) * (target - x) / (u - x))
        dual = max(intercept + q * target for q, intercept in envelope)
        assert primal == dual, (target, primal, dual)
        strict += primal < best_pure
    assert strict > 0
    return len(a) * len(b), len(targets), strict


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks")
    for n, bipartite in ((6, True), (8, True), (4, False), (6, False)):
        vertices, edges, matchings = graph(n, bipartite)
        perfect = [m for m in matchings if 2 * len(m) == n]
        roots, directed = gibbs(vertices, edges, matchings)
        policies, targets, strict = duality(edges, perfect)
        name = f"K{n//2},{n//2}" if bipartite else f"K{n}"
        print(f"{name} PASS  matchings={len(matchings)}  vertex_checks={roots}  "
              f"oriented_edge_checks={directed}  policies={policies}  "
              f"dual_targets={targets}  strict_mixture_gains={strict}")


if __name__ == "__main__":
    main()
