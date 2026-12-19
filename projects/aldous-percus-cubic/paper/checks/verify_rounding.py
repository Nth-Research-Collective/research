#!/usr/bin/env python3
"""Exact checks for the samplewise hard constraint. Python 3.8+, standard library.

Run python3 verify_rounding.py. All costs here are TOTALS, all targets are
edge COUNTS. Divide both by m for the per-edge convention. The code uses no
probabilistic cut bound and no asymptotic constant. For each instance it
computes the sharp cost of one-defect completion subject to forbidding all
previously discarded optimum edges, then checks the hard-versus-dual gap
uniformly over the entire real target interval. The checks compare global
minima by enumeration without simulating the proof's rotation procedure.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import factorial

if not __debug__:
    raise SystemExit("Run without -O so that assertions are enabled.")


def perfect(vertices, index):
    """Enumerate each perfect matching once, recording its edge indices."""
    if not vertices:
        yield ()
        return
    u = vertices[0]
    for j in range(1, len(vertices)):
        e = index.get((u, vertices[j]))
        if e is not None:
            for rest in perfect(vertices[1:j] + vertices[j+1:], index):
                yield (e,) + rest


@lru_cache(None)
def dual_grid(profile):
    """profile[d] is the cheapest excess at exactly d changed edges or None.

    The dual is a continuous maximum of affine functions of the target.
    A maximizing multiplier can be chosen at zero or at a breakpoint of
    min_d (profile[d] - lambda*d), including the full-disagreement target.
    Independently compute the lower convex hull and check equality.
    """
    points = [(d, c) for d, c in enumerate(profile) if c is not None]
    m = len(profile) - 1
    assert points[0] == (0, 0) and points[-1][0] == m
    slopes = {Fraction(0)}
    for (d, c), (e, b) in combinations(points, 2):
        if c <= b:
            slopes.add(Fraction(b-c, e-d))
    lines = [(lam, min(c-lam*d for d, c in points)) for lam in slopes]
    dual = [max(a+x*lam for lam, a in lines) for x in range(m+1)]
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            (u, v), (r, s) = hull[-2:]
            if (s-v)*(x-r) < (y-s)*(r-u):
                break
            hull.pop()
        hull.append((x, y))
    for (u, v), (r, s) in zip(hull, hull[1:]):
        assert v <= s
        for x in range(u, r+1):
            assert dual[x] == v + Fraction((x-u)*(s-v), r-u)
    return tuple(dual)


def verify(weights, matchings, masks, stats):
    m = len(matchings[0])
    costs = [sum(weights[e] for e in p) for p in matchings]
    low = min(costs)
    star = masks[costs.index(low)]  # Fixed enumeration order breaks ties.
    saved = min(weights[e] for e in matchings[costs.index(low)])
    unique = costs.count(low) == 1
    stats["unique"] += unique
    stats["graphs"] += 1

    # Group all perfect matchings and all matchings missing one edge by
    # the exact subset of optimum edges retained. With two free vertices
    # every partial matching has a unique completion in the original graph
    # before imposing forbidden edges. Hence all single deletions suffice.
    best_full, best_partial = {}, {}
    profile = [None]*(m+1)
    for p, bits, c in zip(matchings, masks, costs):
        shared = bits & star
        d = sum(1 for e in p if not ((star >> e) & 1))
        if profile[d] is None or c-low < profile[d]:
            profile[d] = c-low
        if shared not in best_full or c < best_full[shared]:
            best_full[shared] = c
        for e in p:
            mask = shared & ~(1 << e)
            value = c - weights[e]
            if mask not in best_partial or value < best_partial[mask]:
                best_partial[mask] = value

    # For each R the admissible completions Q obey Q intersect star
    # subset R intersect star. Completion can rearrange existing edges.
    # Compute the exact maximum over R of min_Q cost(Q) - cost(R).
    assert 0 in best_full
    modulus = 0
    cheapest = [None]*(m+1)
    for mask, partial_cost in best_partial.items():
        final_cost = min(c for retained, c in best_full.items()
                         if (retained & mask) == retained)
        modulus = max(modulus, final_cost - partial_cost)
        k = m - bin(mask).count("1")
        assert 1 <= k <= m
        if cheapest[k] is None or partial_cost < cheapest[k]:
            cheapest[k] = partial_cost

    # H is constant on each (k-1,k], where its value is H(k). The dual
    # is continuous nondecreasing, so the interval supremum of H-D equals
    # H(k)-D(k-1), even if this difference is never attained.
    dual = dual_grid(tuple(profile))
    hard = [min(y for y in profile[k:] if y is not None) for k in range(m+1)]
    assert hard[0] == dual[0] == 0 and hard[m] == dual[m]
    worst = Fraction(0)
    for k in range(1, m+1):
        assert dual[k-1] <= dual[k] <= hard[k]
        # One-defect witness with exactly m-k optimum edges. For every
        # real target in (k-1,k], its excess is at most the dual there.
        assert cheapest[k] is not None
        # Deleting an optimum edge also saves at least its minimum length.
        assert cheapest[k]-low+saved <= dual[k-1]
        assert low+hard[k] <= cheapest[k]+modulus
        worst = max(worst, hard[k]-dual[k-1])
        stats["intervals"] += 1
        stats["strict_grid_gaps"] += hard[k] > dual[k]
    assert 0 <= worst <= modulus-saved
    stats["positive"] += worst > 0
    stats["sharp_positive"] += worst == modulus-saved and worst > 0


def run(m, bipartite, levels):
    vertices = tuple(range(2*m))
    edges = [e for e in combinations(vertices, 2)
             if not bipartite or e[0] < m <= e[1]]
    index = {e: i for i, e in enumerate(edges)}
    matchings = list(perfect(vertices, index))
    masks = [sum(1 << e for e in p) for p in matchings]
    count = factorial(m) if bipartite else factorial(2*m)//(2**m * factorial(m))
    assert len(set(masks)) == len(masks) == count
    name = "K%d,%d" % (m, m) if bipartite else "K%d" % (2*m)
    stats = Counter()
    if levels:
        # Every array, including arrays with tied optima.
        for w in product(range(1, levels+1), repeat=len(edges)):
            verify(w, matchings, masks, stats)
        assert stats["graphs"] == levels**len(edges)
    else:
        # Three or more simultaneously exchangeable blocks when m >= 6.
        # Length 1 on the planted matching and 2 elsewhere makes every
        # perfect matching active at lambda=1. Check independent pair
        # exchanges explicitly before running the global certificate.
        planted = matchings[0]
        switches = []
        for j in range(0, m-1, 2):
            a, b = edges[planted[j]]
            c, d = edges[planted[j+1]]
            crossed = (index[tuple(sorted((a, d)))], index[tuple(sorted((c, b)))])
            switches.append(sum(1 << e for e in planted[j:j+2] + crossed))
        tied = set()
        for flips in product((0, 1), repeat=len(switches)):
            q = masks[0]
            for flip, switch in zip(flips, switches):
                if flip:
                    q ^= switch
            assert q in masks
            tied.add(q)
        assert len(tied) == 2**len(switches) >= 4
        w = tuple(1 if e in planted else 2 for e in range(len(edges)))
        assert all(sum(w[e]+int(e in planted) for e in p) == 2*m for p in matchings)
        verify(w, matchings, masks, stats)
        # Nonconstant weights with no reliance on a pseudorandom generator.
        for seed in range(1, 9):
            w = tuple(1 + (seed*47 + e*13 + seed*e*e*3) % 67 for e in range(len(edges)))
            verify(w, matchings, masks, stats)
    print("%s: arrays=%d unique=%d intervals=%d strict_grid_gaps=%d" %
          (name, stats["graphs"], stats["unique"], stats["intervals"],
           stats["strict_grid_gaps"]))
    return stats


def main():
    total = Counter()
    for m, bip, levels in ((2, True, 3), (2, False, 3), (3, True, 2),
                           (3, False, 2), (4, True, 0), (4, False, 0), (6, True, 0)):
        total.update(run(m, bip, levels))
    assert total["positive"] and total["sharp_positive"]
    print("Exact one-defect bound: arrays=%d intervals=%d positive_suprema=%d "
          "tight_after_saving=%d" % (total["graphs"], total["intervals"],
                                       total["positive"], total["sharp_positive"]))


if __name__ == "__main__":
    main()
