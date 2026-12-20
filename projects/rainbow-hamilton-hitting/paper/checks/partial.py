#!/usr/bin/env python3
"""Exhaustive partial head-identification tests, using exact integers and fractions."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial

N, K = 6, 4
FIXED = tuple(range(K, N))


def cycles(p):
    seen = set()
    parts = []
    for i in range(len(p)):
        if i in seen:
            continue
        part = []
        while i not in seen:
            seen.add(i)
            part.append(i)
            i = p[i]
        parts.append(tuple(part))
    return tuple(parts)


def compose(q, p):
    return tuple(q[j] for j in p)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def parity(p):
    inversions = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
    return (-1)**inversions


def project(p, k):
    # Follow the forced departures until reaching a free head.
    destinations = []
    for x in range(k):
        y = p[x]
        while y >= k:
            y = p[y]
        destinations.append(y)
    assert sorted(destinations) == list(range(k))
    return tuple(destinations)


def joint_integral(p, r):
    # Integrate the product of ((1-t)^j - (-t)^j) over cycles of
    # p^{-1} r, then multiply by the first trial probability 1/K.
    poly = [1]
    for part in cycles(compose(inverse(p), r)):
        j = len(part)
        nxt = [0] * (len(poly) + j - 1)
        for i, c in enumerate(poly):
            for v in range(j):
                nxt[i+v] += c * (-1)**v * comb(j, v)
        poly = nxt
    return sum(F(a, t+1) for t, a in enumerate(poly)) / K


def agreements(p, r):
    return sum(a == b for a, b in zip(p, r))


def main():
    free = list(permutations(range(K)))
    valid = {}
    masks = {}
    excluded = 0
    successes = 0
    for p in permutations(range(N)):
        forbidden = any(min(part) >= K for part in cycles(p))
        full_mask = 0
        for i, q in enumerate(free):
            full = compose(q + FIXED, p)
            full_mask |= int(len(cycles(full)) == 1) << i
        if forbidden:
            assert full_mask == 0
            excluded += 1
            continue
        s = project(p, K)
        midway = project(p, N-1)
        assert project(midway, K) == s
        assert parity(p) == -parity(midway)
        assert parity(midway) == -parity(s)
        assert parity(p) == (-1)**(N-K)*parity(s)
        for i, q in enumerate(free):
            full = compose(q + FIXED, p)
            reduced = compose(q, s)
            assert project(full, K) == reduced
            assert len(cycles(full)) == len(cycles(reduced))
            assert bool(full_mask & (1 << i)) == (len(cycles(reduced)) == 1)
        valid[p] = s
        masks[p] = full_mask
        successes += bin(full_mask).count("1")
    assert len(valid) + excluded == factorial(N)
    assert len(valid) == K * factorial(N-1)
    assert set(valid.values()) == set(free)
    assert successes == len(valid)*factorial(K-1)
    print("full maps=%d excluded=%d valid=%d projected maps=%d free identifications=%d" %
          (factorial(N), excluded, len(valid), len(set(valid.values())), len(free)))
    print("sign and success checks on %d valid trials, %d Hamiltonian" %
          (len(valid)*len(free), successes))

    integrals = {(a,b):joint_integral(a,b) for a in free for b in free}
    counts = {}
    for key, prob in integrals.items():
        exact = len(free)*prob
        assert exact.denominator == 1
        counts[key] = exact.numerator
    worst = 0
    pairs = 0
    for p, a in valid.items():
        for r, b in valid.items():
            changed = sum(x != y and u == v
                          for x,y,u,v in zip(p, r, a, b))
            touched = sum(x>=K or y>=K for x,y in zip(p[:K], r[:K]))
            assert changed <= touched <= 2*(N-K)
            gain = agreements(a,b)-agreements(p,r)
            assert gain <= 2*(N-K)
            worst = max(worst, gain)
            assert bin(masks[p] & masks[r]).count("1") == counts[a,b]
            pairs += 1
    assert worst == 2*(N-K)
    print("ordered pairs=%d agreement gain maximum=%d exact joint counts verified" %
          (pairs,worst))

    # Include a nonuniform subfamily with repetitions so the second
    # moment comparison also sees nonconstant counts and sign imbalance.
    for name, weights in [
            ("all", {p:1 for p in valid}),
            ("weighted", {p:1+int(p[0]==4)+2*int(p[2]==3) for p in valid
                          if p[1]<p[4] and (p[0]+p[3]+p[5])%3 != 1})]:
        z = Counter()
        for p, w in weights.items():
            z[valid[p]] += w
        m = sum(z.values())
        signed = sum(w*parity(p) for p,w in weights.items())
        assert signed == (-1)**(N-K)*sum(w*parity(a) for a,w in z.items())
        x = [sum(w for p,w in weights.items() if masks[p] & (1<<i))
             for i in range(len(free))]
        ex = F(sum(x),len(x))
        ex2 = F(sum(t*t for t in x),len(x))
        predicted = sum(wa*wb*integrals[a,b]
                        for a,wa in z.items() for b,wb in z.items())
        assert ex == F(m,K)
        assert ex2 == predicted
        if name == "weighted":
            assert signed != 0 and ex2 > ex**2
        print("%s M=%d signed=%d EX=%s EX2=%s" % (name,m,signed,ex,ex2))
    print("partial identification checks passed")


if __name__ == "__main__":
    main()
