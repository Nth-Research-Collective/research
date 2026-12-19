"""Exact finite analogues of the two eighth-moment inequalities.
The test covers deterministic coefficients and finite without-replacement
sampling. It does not estimate exceptional probabilities in the paper.
"""
from itertools import product, permutations
from math import prod, perm
from fractions import Fraction
from random import Random
from collections import Counter

count = Counter()
rng = Random(4311193)


def partitions(k):
    """Multiplicity types of set partitions, with multiplicities."""
    patterns = Counter({(): 1})
    for _ in range(k):
        new = Counter()
        for sizes, weight in patterns.items():
            new[(1,) + sizes] += weight
            for i in range(len(sizes)):
                joint = list(sizes)
                joint[i] += 1
                new[tuple(sorted(joint))] += weight
        patterns = new
    return patterns


types = partitions(8)
assert sum(types.values()) == 4140
for m in range(3, 8):
    for _ in range(4):
        weights = [rng.randrange(8) for i in range(m)]
        for s in range(1, min(m//2 + 1, 5)):
            mean8 = Fraction(sum(sum(w)**8 for w in permutations(weights, s)),
                             perm(m, s))
            total = 0
            for sizes, multiplicity in types.items():
                if len(sizes) <= s:
                    total += multiplicity * prod(
                        Fraction(s * sum(w**p for w in weights), m-s+1)
                        for p in sizes)
            assert mean8 <= total
            count["sample_moments"] += 1

# Row scores have independent uniform price numerators in [0, M).
# Distinct offsets prohibit ties. An interval of width t lattice units
# contains at most t points of the price lattice after conditioning on
# the nonselected coordinates.
for m in range(2, 7):
    M = 5
    offsets = [10 * rng.randrange(-2, 3) + j for j in range(m)]
    for t in (1, 2, 3):
        moments = [0 for q in range(m+1)]
        for draws in product(range(M), repeat=m):
            scores = [10*x+d for x, d in zip(draws, offsets)]
            least = min(scores)
            assert scores.count(least) == 1
            hits = sum(least < x <= least+10*t for x in scores)
            for q in range(1, m+1):
                moments[q] += perm(hits, q)
            count["row_vectors"] += 1
        for q in range(1, m+1):
            assert moments[q] <= perm(m, q) * t**q * M**(m-q)
            count["factorial_moments"] += 1
print("PASS lowrank", *(f"{k}={count[k]}" for k in sorted(count)))
