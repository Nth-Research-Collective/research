#!/usr/bin/env python3
"""Exact checks on the two directions of auxiliary deletion.

The examples are audits of finite identities, not evidence for a limit.
They use only the Python standard library.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def subsets(items, size):
    return map(frozenset, combinations(sorted(items), size))


def all_seen(B, n):
    return all(len({e[c] for e in B}) == n for c in range(3))


def reverse(n, I, m, M, q):
    # If n=3 fix exactly I as the set meeting Z=(2,2,2).
    # If n=2 use no deletion Z. In both cases the legal pool has size 8.
    legal = frozenset(product(range(2), repeat=3))
    assert not I & legal
    by_record = defaultdict(Counter)
    weighted_draws = 0
    prefix_fails = 0
    for G in subsets(legal, m - len(I)):
        H = G | I
        for B in subsets(H, M):
            if not all_seen(B, n):
                continue
            for T in subsets(G, q):
                B0 = B - T
                if not all_seen(B0, n):
                    prefix_fails += 1
                    continue
                by_record[(G - T, B0)][T] += 1
                weighted_draws += 1
    assert by_record and prefix_fails
    completions = set()
    for (F, B0), dist in by_record.items():
        allowed = set(subsets(legal - F, q))
        assert set(dist) == allowed
        count = comb(q, M - len(B0))
        assert all(mult == count for mult in dist.values())
        completions.add(count)
    assert len(completions) >= 2
    print("reverse n=%d m=%d M=%d q=%d records=%d valid=%d rejected=%d" %
          (n, m, M, q, len(by_record), weighted_draws, prefix_fails))


def survival(G, U, q):
    # Test the conditional case when U belongs to G, and the unconditional
    # case when U is a nonedge. Use all perfect matchings of the residual cube.
    rows, cols, colors = (sorted(set(range(4)) - {u}) for u in U)
    matchings = [frozenset(zip(rows, pi, sigma))
                 for pi in permutations(cols) for sigma in permutations(colors)]
    matchings = [P for P in matchings if P <= G]
    assert matchings
    z = len(matchings)
    g, draws = len(G) - int(U in G), q - int(U in G)
    den = comb(g, draws)
    direct = [sum(T.isdisjoint(P) for P in matchings) for T in subsets(G, q)
              if U not in G or U in T]
    assert len(direct) == den
    first = Fraction(sum(direct), den * z)
    second = Fraction(sum(k*k for k in direct), den * z*z)
    assert first == Fraction(comb(g - len(rows), draws), den)
    assert second == Fraction(sum(comb(g - len(P | Q), draws)
                                  for P in matchings for Q in matchings),
                              den * z*z)
    print("survival edge=%d g=%d draws=%d PM=%d ER=%s ER2=%s" %
          (U in G, g, draws, z, first, second))


if __name__ == "__main__":
    reverse(2, frozenset(), 6, 4, 2)
    reverse(3, frozenset({(2, 0, 1), (1, 2, 0), (0, 1, 2), (2, 1, 2)}),
            9, 6, 2)
    cube = frozenset(e for e in product(range(4), repeat=3)
                     if (e[0] + 2*e[1] + e[2]) % 3)
    survival(cube, (0, 0, 0), 3)
    survival(cube, (1, 0, 0), 3)
    print("reverse sampling checks passed")
