#!/usr/bin/env python3
"""Exact consistency tests for the first-return integral and the sign count.

Python standard library only. All polynomial coefficients, permutation counts
and probabilities use integers or exact fractions. No data files are needed.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial


def partitions(n, start=2):
    if n == 0:
        yield ()
    for l in range(start, n + 1):
        for rest in partitions(n - l, l):
            yield (l,) + rest


def representative(n, parts):
    p = list(range(n))
    t = 0
    for l in parts:
        p[t:t + l] = list(range(t + 1, t + l)) + [t]
        t += l
    assert t <= n
    return tuple(p)


def cycles(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i in seen:
            continue
        l = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            l += 1
        lengths.append(l)
    return tuple(sorted(lengths))


def one_cycle(p):
    i = p[0]
    visited = 1
    while i != 0:
        i = p[i]
        visited += 1
    return visited == len(p)


def compose(q, p):
    return tuple(q[i] for i in p)


def inverse(p):
    r = list(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def integral(parts):
    # Coefficients in ascending order. The x^l term of each factor cancels.
    poly = [1]
    for l in parts:
        new = [0] * (len(poly) + l - 1)
        for j in range(l):
            for i, a in enumerate(poly):
                new[i + j] += a * (-1)**j * comb(l, j)
        poly = new
    return sum(F(a, j + 1) for j, a in enumerate(poly))


def pair_check():
    n = 8
    # Every possible count k of differing rows and every relative cycle type.
    # Simultaneously conjugating Q and the representative preserves both tests.
    all_q = list(permutations(range(n)))
    for k in range(n + 1):
        for parts in partitions(k):
            p = representative(n, parts)
            count = sum(one_cycle(q) and one_cycle(compose(q, p)) for q in all_q)
            prob = F(count, factorial(n))
            assert prob == integral(parts) / n
            if (k - len(parts)) % 2:
                assert count == 0
            print("n=%d k=%d moved_cycles=%s joint=%s" % (n, k, parts, prob))


def example_check():
    # Full enumeration with repeated triples and different colours on a pair.
    n = 4
    rows = [[(j, (i + j + b) % n) for j in range(n) for b in range(2)]
            for i in range(n)]
    rows[0] += [(0, 0)]
    rows[1] += [(0, 0)]
    rows[2] += [(1, 2)]
    mult = Counter()
    for choices in product(*rows):
        p, colours = zip(*choices)
        if len(set(p)) == len(set(colours)) == n:
            mult[p] += 1
    all_q = list(permutations(range(n)))
    sign = {p: (-1)**(n - len(cycles(p))) for p in all_q}
    M = sum(mult.values())
    L = sum(sign[p] * m for p, m in mult.items())
    assert M > len(mult) > 1
    det_avg = 0
    for z in product((-1, 1), repeat=n):
        mat = [[sum(z[c] for h, c in row if h == j) for j in range(n)]
               for row in rows]
        for p in all_q:
            v = sign[p]
            for i in range(n):
                v *= z[i] * mat[i][p[i]]
            det_avg += v
    assert F(det_avg, 2**n) == L
    X = [sum(m for p, m in mult.items() if one_cycle(compose(q, p)))
         for q in all_q]
    EX = F(sum(X), len(X))
    EX2 = F(sum(x*x for x in X), len(X))
    pair_sum = F(0)
    for p, m in mult.items():
        for r, t in mult.items():
            parts = [l for l in cycles(compose(inverse(p), r)) if l != 1]
            pair_sum += m * t * integral(parts) / n
    assert EX == F(M, n) and EX2 == pair_sum
    print("example n=%d M=%d distinct_maps=%d signed=%d EX=%s EX2=%s" %
          (n, M, len(mult), L, EX, EX2))


if __name__ == "__main__":
    pair_check()
    example_check()
    print("joining checks passed")
