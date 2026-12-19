#!/usr/bin/env python3
"""Finite checks for single-edge sensitivity and conditional variance.

Run with Python 3.8+ (standard library). These are deterministic examples,
not a simulation or a proof for the exponential model. The inner threshold
is 2 with inverse temperature log(2), so all activities are rational.
None represents an edge censored above both thresholds. Small examples
use a finite product law with a large absent atom to check the martingale
calculation, including averaging over all unexposed coordinates.
"""
from collections import Counter, namedtuple
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions for the checks")

Graph = namedtuple("Graph", "N m edges")
State = namedtuple("State", "active marks rewards value")
ZERO, ONE = Q(0), Q(1)


def graph(bipartite, m):
    if bipartite:
        return Graph(m, m, tuple(product(range(m), range(m, 2*m))))
    return Graph(2*m, m, tuple(combinations(range(2*m), 2)))


def solve(G, costs, d, depth, T, penalty):
    # Compute degrees BEFORE removing any edges of the inner graph.
    inner = [i for i, w in enumerate(costs) if w is not None and w <= 2]
    degree = Counter(v for i in inner for v in G.edges[i])
    active = {i: 2**(2-costs[i]) for i in inner
              if all(degree[v] <= d for v in G.edges[i])}
    neighbors = [[] for _ in range(2*G.m)]
    for i, z in active.items():
        v, u = G.edges[i]
        neighbors[v].append((u, z))
        neighbors[u].append((v, z))

    @lru_cache(None)
    def x(v, deleted, k):
        if k == 0:
            return ONE
        return ONE / (ONE + sum(z*x(u, deleted | (1 << v), k-1)
                                for u, z in neighbors[v] if not deleted & (1 << u)))

    def oriented(v, u, z):
        return min(ONE, z*x(v, 0, depth)*x(u, 1 << v, depth))

    marks = [ZERO]*len(costs)
    for i, z in active.items():
        v, u = G.edges[i]
        marks[i] = (oriented(v, u, z) + oriented(u, v, z)) / 2

    # No outer trimming. Optimize over all partial matchings by splitting
    # on whether the first available vertex is unmatched or has a partner.
    rewards = [ZERO if w is None else max(ZERO, T-w-penalty*g)
               for w, g in zip(costs, marks)]
    options = [[] for _ in range(2*G.m)]
    for (v, u), r in zip(G.edges, rewards):
        if r > 0:
            assert v < u
            options[v].append((u, r))

    @lru_cache(None)
    def best(mask):
        if not mask:
            return ZERO
        first = mask & -mask
        rest = mask ^ first
        value = best(rest)
        for u, r in options[first.bit_length()-1]:
            if rest & (1 << u):
                value = max(value, r + best(rest ^ (1 << u)))
        return value

    y = T - best((1 << (2*G.m))-1)/G.m
    assert ZERO <= y <= T and isinstance(y, Q)
    return State(active, marks, rewards, y)


def radius_bound(d, depth):
    return 2*sum((2*d)**j for j in range(depth+1))


def compare(G, i, a, b, d, depth, T, counts):
    # Single-coordinate changes can add/remove retained edges only at
    # the endpoints of i. Distances are in the old/new trimmed union.
    endpoints = set(G.edges[i])
    union = a.active.keys() | b.active.keys()
    changed = {j for j in union if a.active.get(j) != b.active.get(j)}
    assert all(endpoints.intersection(G.edges[j]) for j in changed)
    assert max(Counter(v for j in union for v in G.edges[j]).values(), default=0) <= 2*d
    ball = endpoints
    for _ in range(depth):
        previous = ball
        ball = previous | {v for j in union if previous.intersection(G.edges[j])
                           for v in G.edges[j]}
    assert len(ball) <= radius_bound(d, depth)
    for j, edge in enumerate(G.edges):
        if a.marks[j] != b.marks[j]:
            assert ball.intersection(edge)
            if depth and not previous.intersection(edge):
                counts["at_radius"] += 1
        if a.rewards[j] != b.rewards[j]:
            assert ball.intersection(edge)
    diff = abs(a.value-b.value)
    assert diff <= T*len(ball)/G.m <= T*radius_bound(d, depth)/G.m
    counts["pairs"] += 1
    counts["changed_y"] += int(diff > 0)
    counts["trim_effects"] += int(bool(changed - {i}))
    return diff


def exhaustive(bipartite, d, depth, T, penalty, atoms):
    G = graph(bipartite, 2)
    # Conditional on presence, each finite atom is equally likely.
    assert atoms[0] is None and max(atoms[1:]) <= max(T, 2)
    p = Q(1, 4)
    assert p <= max(T, Q(2))/G.N
    probs = (ONE-p,) + (p/(len(atoms)-1),)*(len(atoms)-1)
    n = len(G.edges)
    states = {w: solve(G, w, d, depth, T, penalty) for w in product(atoms, repeat=n)}
    counts = Counter(states=len(states))
    oscillations = []
    for i in range(n):
        maximum = ZERO
        for rest in product(atoms, repeat=n-1):
            row = [states[rest[:i]+(c,)+rest[i:]] for c in atoms]
            for a, b in combinations(row, 2):
                maximum = max(maximum, compare(G, i, a, b, d, depth, T, counts))
        oscillations.append(maximum)

    # At each node, the children already average over all future draws.
    # The first child sets the next coordinate to the absent atom.
    values = {w: state.value for w, state in states.items()}
    for i in reversed(range(n)):
        parent = {}
        for prefix in product(atoms, repeat=i):
            row = [values[prefix+(c,)] for c in atoms]
            mean = sum(q*z for q, z in zip(probs, row))
            variance = sum(q*(z-mean)**2 for q, z in zip(probs, row))
            absent = sum(q*(z-row[0])**2 for q, z in zip(probs, row))
            span = max(row)-min(row)
            assert max(abs(z-mean) for z in row) <= span <= oscillations[i]
            assert absent == variance + (row[0]-mean)**2
            assert variance <= absent <= p*span**2 <= p*(T*radius_bound(d, depth)/G.m)**2
            parent[prefix] = mean
            counts["prefixes"] += 1
            counts["positive_var"] += int(variance > 0)
        values = parent
    assert counts["positive_var"] > 0
    return counts


def path_examples(bipartite):
    # Long paths test mark propagation beyond the endpoints. Adding a
    # chord can send both original degrees above d=2 at the same time.
    G = graph(bipartite, 8)
    order = [v for pair in zip(range(8), range(8, 16)) for v in pair] if bipartite else list(range(16))
    def index(u, v):
        return G.edges.index(tuple(sorted((order[u], order[v]))))

    initial = [None]*len(G.edges)
    for j in range(15):
        initial[index(j, j+1)] = 1+j % 2
    initial[index(0, 15)] = 3  # outer-only edge
    T = Q(7, 2)
    counts = Counter()
    for depth in range(5):
        before = counts["at_radius"]
        for i in (index(3, 10), index(7, 8), index(0, 15)):
            row = []
            for c in (None, 1, 2, 3):
                costs = initial.copy()
                costs[i] = c
                row.append(solve(G, costs, 2, depth, T, Q(5, 2)))
                counts["states"] += 1
            for a, b in combinations(row, 2):
                compare(G, i, a, b, 2, depth, T, counts)
        if depth:
            assert counts["at_radius"] > before
    return counts


def main():
    total = Counter()
    for bipartite, name in ((True, "K2,2 and K8,8"), (False, "K4 and K16")):
        counts = exhaustive(bipartite, 1 if bipartite else 2, 2, Q(7, 2), Q(4), (None, 1, 2, 3))
        counts += exhaustive(bipartite, 2, 1, Q(3, 2), Q(1, 2), (None, 1, 2))
        counts += path_examples(bipartite)
        assert counts["trim_effects"] > 0 and counts["changed_y"] > 0
        print(name, dict(sorted(counts.items())))
        total += counts
    print("PASS concentration checks", dict(sorted(total.items())))


if __name__ == "__main__":
    main()
