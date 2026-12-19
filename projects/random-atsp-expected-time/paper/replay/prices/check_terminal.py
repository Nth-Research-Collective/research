"""Check finite combinatorial identities in the simultaneous tour lemma.

The tree successor map points towards a single missing-row root.
Test chord descriptions and the fourth-array links when a reserved
row belongs to the already switched support. No asymptotic claim
is inferred from these checks.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def cycles(p):
    seen = set()
    for i in range(len(p)):
        if i in seen:
            continue
        x, row = i, []
        while x not in seen:
            row.append(x)
            seen.add(x)
            x = p[x]
        assert x == i
        if len(row) > 1:
            yield row


def rooted_trees(n):
    # Rank 0 is the root
    for rest in product(range(n), repeat=n-1):
        succ = (None,) + rest
        for j in range(1, n):
            v = j
            for _ in range(n):
                if v == 0:
                    break
                v = succ[v]
            else:
                break
        else:
            yield succ


def test_descriptions(n=5):
    count = 0
    for succ in rooted_trees(n):
        for p in permutations(range(n)):
            out = list(range(n))
            queried = set()
            for part in cycles(p):
                chords = [(v, p[v]) for v in part if succ[v] != p[v]]
                assert chords
                for (u, v), (w, _) in zip(chords, chords[1:] + chords[:1]):
                    out[u] = v
                    while v != w:
                        assert v not in queried
                        queried.add(v)
                        out[v] = succ[v]
                        v = out[v]
                        assert v is not None
            assert tuple(out) == p
            assert all(p[v] != v and p[succ[v]] != succ[v] for v in queried)
            count += 1
    return count


def test_links(n=7):
    count = touched = 0
    for tau in permutations(range(n)):
        free = [j for j, k in enumerate(tau) if j == k]
        for u, w in permutations(free, 2):
            for a, b in combinations([v for v in range(n) if v not in (u, w)], 2):
                first = {(a, u), (w, tau[a])}
                second = {(b, u), (w, tau[b])}
                assert first.isdisjoint(second)
                # Switch (a,u,w) in current, not optimal, coordinates
                updated = list(tau)
                updated[a], updated[u], updated[w] = u, w, tau[a]
                assert sorted(updated) == list(range(n))
                assert {(a, updated[a]), (w, updated[w])} == first
                count += 1
                touched += a != tau[a]
    assert touched
    return count, touched


def test_reserves(n=5):
    count = 0
    for tau in permutations(range(n)):
        for d in range(n+1):
            left, right = Counter(), Counter()
            for params in permutations(range(n)):
                sample = params[:d]
                left[frozenset(sample)] += 1
                right[frozenset(tau[i] for i in sample)] += 1
            assert len(left) == comb(n, d) and len(set(left.values())) == 1
            assert left == right
            count += 1
    return count


if __name__ == "__main__":
    print("Tree and switch descriptions:", test_descriptions())
    print("Direct links (all, reserved row in prior support):", test_links())
    print("Uniform reserve and image laws:", test_reserves())
