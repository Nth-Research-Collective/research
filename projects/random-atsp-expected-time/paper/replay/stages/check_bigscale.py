"""Finite checks for the guide, inverse wiring, length order and repair.
Python 3, standard library. No claims of checking asymptotic tails.
"""
from itertools import permutations, combinations
from collections import Counter
from fractions import Fraction
from math import factorial
from random import Random


def cycles(P):
    seen = set()
    out = []
    for v in sorted(P):
        if v in seen:
            continue
        path, x = [], v
        while x not in seen:
            path.append(x)
            seen.add(x)
            x = P[x]
        assert x == v
        out.append(tuple(path))
    return out


def merged(P, i, k):
    # P is the permutation in city coordinates, k owns the target column.
    A = P.copy()
    A[i], A[k] = A[k], A[i]
    a = A.pop(i)
    for x in A:
        if A[x] == i:
            A[x] = a
    return A


def test_splices():
    total = exits = 0
    for n in range(2, 8):
        for vals in permutations(range(n)):
            q = dict(enumerate(vals))  # initial unlabelled guide identity
            parts = cycles(q)
            back = {x: s for s in parts for x in s}
            for i in range(n):
                for j in range(n):
                    v = q[j]
                    if v == i:
                        continue
                    total += 1
                    newq = {c: (v if a == i else a)
                            for c, a in q.items() if c != j}
                    newP = {x: (i if x == j else x)
                            for x in range(n) if x != i}
                    sigma = {x: newq[c] for x, c in newP.items()}
                    assert sigma == merged(q, i, j)
                    after = cycles(sigma)
                    assert len(set(after) - set(parts)) <= 2
                    if v in back[i]:
                        continue
                    exits += 1
                    s, t = len(back[i]), len(back[v])
                    old = [c for c in parts if i not in c and v not in c]
                    assert set(old) <= set(after)
                    new, = set(after) - set(old)
                    assert set(new) == (set(back[i]) | set(back[v])) - {i}
                    assert len(new) == s+t-1
                    x = j
                    for _ in range(s):
                        x = sigma[x]
                    assert x == v
                    if s == min(map(len, parts)):
                        assert min(map(len, after)) >= s
                        assert {c for c in after if len(c) == s} <= set(parts)
    return total, exits


def test_repair():
    tests = 0
    for n in range(3, 9):
        for vals in permutations(range(n)):
            P = dict(enumerate(vals))
            parts = cycles(P)
            if min(map(len, parts)) < 2:
                continue
            for g in range(2, min(map(len, parts)) + 1):
                for size in range(2, n//g+1):
                    for cuts in combinations(range(n), size):
                        good = True
                        for v in cuts:
                            x = v
                            for _ in range(1, g):
                                x = P[x]
                                if x in cuts:
                                    good = False
                                    break
                            if not good:
                                break
                        if not good:
                            continue
                        for suffix in permutations(cuts[1:]):
                            seq = (cuts[0],)+suffix
                            newP = P.copy()
                            for a,b in zip(seq, seq[1:]+seq[:1]):
                                newP[a] = P[b]
                            assert min(map(len, cycles(newP))) >= g
                            tests += 1
    return tests


def test_counts():
    tests = 0
    for g in range(2, 8):
        for w in range(1, 11):
            # coefficients of the product of the g-1 truncated exponential series
            a = [Fraction(1)] + [Fraction(0)]*w
            for _ in range(g-1):
                a = [sum(a[j]/factorial(k-j) for j in range(k+1))
                     for k in range(w+1)]
            for b, v in enumerate(a):
                assert v == Fraction((g-1)**b, factorial(b))
                assert v <= Fraction(g**w * w**(w-b), factorial(w))
                tests += 1
    return tests


def test_epochs():
    rng = Random(813)
    trials = 2000
    for trial in range(trials):
        n, g = 45, 6
        a = list(range(n))
        if trial % 3:
            rng.shuffle(a)
        P = dict(enumerate(a))
        priority = {(s,i): rng.random() for s in range(1, g) for i in P}
        last, peels, post, first = (0, 0), 0, 0, False
        for _ in range(30):
            cs = cycles(P)
            if min(map(len, cs)) >= g:
                first = True
            if first and (rng.random() < .35 or min(map(len, cs)) >= g):
                i = rng.choice(list(P))
                j = rng.choice([x for x in P if P[x] != i])
                peels += 1
            else:
                s = min(map(len, cs))
                c = min((c for c in cs if len(c) == s),
                        key=lambda c: priority[s,min(c)])
                i = rng.choice(c)
                j = rng.choice([x for x in P if P[x] not in c])
                if first:
                    post += 1
                else:
                    current = (s, priority[s,min(c)])
                    assert current > last
                    last = current
            P = merged(P, i, j)
            if first:
                assert post + sum(len(c) < g for c in cycles(P)) <= 2*peels
    return trials


if __name__ == '__main__':
    print("Valid splices and exits:", test_splices())
    print("Spaced repair cycles:", test_repair())
    print("Length sums:", test_counts())
    print("Seeded mixed epochs:", test_epochs())
