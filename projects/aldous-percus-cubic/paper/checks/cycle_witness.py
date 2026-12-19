#!/usr/bin/env python3
"""Construct the one-deletion witness in Lemma 15.
Costs and disagreements use totals. Python 3.10+, no third-party modules.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def edge(a, b):
    return (a, b) if a < b else (b, a)


def matchings(vertices, edges):
    if not vertices:
        yield frozenset()
        return
    a = min(vertices)
    for b in sorted(vertices - {a}):
        if edge(a, b) in edges:
            for rest in matchings(vertices - {a, b}, edges):
                yield rest | {edge(a, b)}


def cycles(p, q):
    # Consecutive old/new edge pairs, with q_i hitting p_i and p_{i+1}.
    old = {a: b for u, v in p-q for a, b in ((u, v), (v, u))}
    new = {a: b for u, v in q-p for a, b in ((u, v), (v, u))}
    unseen = set(old)
    while unseen:
        x = start = min(unseen)
        pairs = []
        while True:
            y, z = old[x], new[old[x]]
            pairs.append((edge(x, y), edge(y, z)))
            unseen.remove(x)
            unseen.remove(y)
            x = z
            if x == start:
                break
        yield pairs


def is_matching(r):
    return len(set().union(*r)) == 2*len(r)


def interpolate(m, all_p, star, w, p, q, lam, target, stats):
    # target is m*t, in count units. Modified costs also use totals.
    assert len(p-star) < target < len(q-star)
    modified = {e: c + lam*(e in star) for e, c in w.items()}
    def total(r, costs):
        return sum(costs[e] for e in r)
    optimum = total(p, modified)
    assert optimum == total(q, modified)
    work = p
    for seq in cycles(p, q):
        inc = [modified[b]-modified[a] for a, b in seq]
        assert sum(inc) == 0
        after = (work - {a for a, _ in seq}) | {b for _, b in seq}
        assert is_matching(after) and total(after, modified) == optimum
        if len(after - star) < target:
            stats["full cycles before interpolation"] += 1
            work = after
            continue
        prefix = [0]
        for d in inc:
            prefix.append(prefix[-1] + d)
        k = prefix.index(max(prefix))
        seq = seq[k:] + seq[:k]
        if k:
            stats["nonzero rotations"] += 1
        # Stop one step BEFORE the first crossing, even if it is step one.
        for j, (a,b) in enumerate(seq):
            assert len(work) == m and total(work, modified) <= optimum
            assert len(work-star) < target
            new = (work - {a}) | {b}
            if len(new-star) >= target:
                break
            work = new
        else:
            raise AssertionError("No crossing in rotated cycle")
        k = -(-target.numerator // target.denominator)
        assert len(work - star) == k-1
        assert a in star and b not in star
        assert total(work, w) <= optimum - lam*(m-target)
        if j == 0:
            assert is_matching(work)
            stats["empty prefixes"] += 1
        else:
            assert not is_matching(work)
            stats["nonempty prefixes"] += 1
        work = work - {a}
        assert is_matching(work) and len(work) == m-1
        assert len(work & star) == m-k
        forbidden = star-work
        assert not (work & forbidden)
        final = [r for r in all_p if not r & forbidden]
        assert final and all(len(r-star) >= target for r in final)
        charge = min(total(r,w) for r in final) - total(work,w)
        saved = min(w[e] for e in star)
        assert total(work, w) <= optimum - lam*(m-target) - saved
        assert min(total(r,w) for r in all_p if len(r-star) >= target) <= (
            optimum - lam*(m-target) + charge - saved)
        stats["one deletion"] += 1
        stats["targets"] += 1
        return
    raise AssertionError("No crossing cycle")


def check_rounding():
    rng = Random(421357)
    stats = Counter()
    for m in range(2, 6):
        for bip in (False, True):
            vertices = set(range(2*m))
            edges = {e for e in combinations(vertices, 2) if not bip or e[0] < m <= e[1]}
            all_p = list(matchings(vertices, edges))
            for trial in range(30):
                # Include degenerate exposed faces with many tied cycle flips.
                if trial == 0:
                    w = {e: 1 if e in all_p[0] else 2 for e in edges}
                else:
                    w = {e: rng.randrange(1, 10001) for e in sorted(edges)}
                cost = {p: sum(w[e] for e in p) for p in all_p}
                star = min(all_p, key=cost.get)
                assert sum(c == cost[star] for c in cost.values()) == 1
                dist = {p: len(p-star) for p in all_p}
                cheapest = {}
                for p in all_p:
                    x = dist[p]
                    cheapest[x] = min(cheapest.get(x, cost[p]), cost[p])
                # The dual minimum at a fixed lambda only needs the cheapest
                # matching at each attainable integer disagreement.
                for x, y in combinations(sorted(cheapest), 2):
                    lam = F(cheapest[y]-cheapest[x], y-x)
                    if lam <= 0:
                        continue
                    if any(v-lam*d < cheapest[x]-lam*x for d, v in cheapest.items()):
                        continue
                    p = next(p for p in all_p if dist[p] == x and cost[p] == cheapest[x])
                    q = next(p for p in all_p if dist[p] == y and cost[p] == cheapest[y])
                    # In a tied face also force a union of several short cycles.
                    if trial == 0 and x == 0 and y == m and m % 2 == 0:
                        pairs = sorted(star)
                        q = frozenset(edge(a, pairs[i ^ 1][1])
                                      for i, (a, b) in enumerate(pairs))
                        assert q in cost and cost[q] == cheapest[y] and dist[q] == y
                    stats["active pairs"] += 1
                    for twice in range(2*x+1, 2*y):
                        interpolate(m, all_p, star, w, p, q, lam, F(twice, 2), stats)
                stats["graphs"] += 1
    for key in ("full cycles before interpolation", "nonzero rotations", "empty prefixes", "nonempty prefixes"):
        assert stats[key]
    for key in sorted(stats):
        print(key, stats[key])


if __name__ == "__main__":
    check_rounding()
