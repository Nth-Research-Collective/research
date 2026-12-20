#!/usr/bin/env python3
"""Finite checks for the random-lift Hamiltonicity argument.

Run with 'python3 lift_checks.py' using Python 3.10+ and the standard library.
The tests check algebra and finite counts only. They do not establish any limit.
Matrices use rows as source states and column vectors for functions.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, pi, prod, sqrt


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, scale=1):
    return [[x + scale*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col) if x and y)
             for col in cols] for row in a]


def det(a):
    """Bareiss elimination using exact divisions, including the empty determinant."""
    a = [list(map(Q, row)) for row in a]
    n = len(a)
    if not n:
        return Q(1)
    sign, prev = 1, Q(1)
    for j in range(n-1):
        if not a[j][j]:
            r = next((i for i in range(j+1, n) if a[i][j]), None)
            if r is None:
                return Q(0)
            a[j], a[r] = a[r], a[j]
            sign *= -1
        pivot = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                a[i][k] = (a[i][k]*pivot - a[i][j]*a[j][k])/prev
        prev = pivot
    return sign*a[-1][-1]


def inverse(a):
    n = len(a)
    m = [list(map(Q, row + unit)) for row, unit in zip(a, eye(n))]
    for j in range(n):
        r = next(i for i in range(j, n) if m[i][j])
        m[r], m[j] = m[j], m[r]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(n):
            if i != j and m[i][j]:
                c = m[i][j]
                m[i] = [x-c*y for x, y in zip(m[i], m[j])]
    return [row[n:] for row in m]


def prime(p):
    """Product of nonstationary eigenvalues of I-p, for row-stochastic p."""
    assert all(sum(row) == 1 for row in p)
    n = len(p)
    return det(add(add(eye(n), p, -1), [[Q(1, n)]*n for _ in p]))


def path_data(counts):
    r = 1 + max(max(ij) for ij in counts)
    A = [[0]*r for _ in range(r)]
    for (i, j), k in counts.items():
        A[i][j] += k
        A[j][i] += k
    L = list(map(sum, A))
    assert r % 2 == 0 and all(L[i] == L[i ^ 1] > 0 for i in range(r))
    P = [[Q(x, L[i]) for x in A[i ^ 1]] for i in range(r)]
    return L, P


def brute(counts):
    """Enumerate every labelled wiring. The involution interchanges 2i and 2i+1."""
    L, _ = path_data(counts)
    lists = [[] for _ in L]
    for (i, j), k in counts.items():
        for _ in range(k):
            a, b = (i, len(lists[i])), (j, len(lists[j]) + (i == j))
            lists[i].append(a)
            lists[j].append(b)
    paths = {}
    cursor = Counter()
    for (i, j), k in counts.items():
        for _ in range(k):
            a = lists[i][cursor[i]]
            cursor[i] += 1
            b = lists[j][cursor[j]]
            cursor[j] += 1
            paths[a], paths[b] = b, a
    good = total = 0
    for targets in product(*(permutations(t) for t in lists[1::2])):
        links = {}
        for i, perm in enumerate(targets):
            for a, b in zip(lists[2*i], perm):
                links[a], links[b] = b, a
        v = (0, 0)
        seen = set()
        while v not in seen:
            seen.update((v, paths[v]))
            v = links[paths[v]]
        good += len(seen) == len(links)
        total += 1
    return Q(good, total)


def tree_count(H, m):
    """A directed matrix-tree cofactor on active types only."""
    active = [i for i, x in enumerate(m) if x][1:]
    a = [[m[i]*(i == j)-H[i][j] for j in active] for i in active]
    if len(a) == 3:
        (a, b, c), (d, e, f), (g, h, i) = a
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    return int(det(a))


def best(counts):
    """Exact BEST count. Pivot on a spanning tree of the type-pair quotient."""
    L, _ = path_data(counts)
    r = len(L)
    tree, seen = [], {0}
    while len(seen) < r//2:
        i, j = next((i, j) for i, j in counts if (i//2 in seen) != (j//2 in seen))
        tree.append(((i, j), i//2 in seen))
        seen.update((i//2, j//2))
    loops = [e for e in counts if e[0] == e[1]]
    others = [e for e in counts if e not in loops and e not in dict(tree)]
    fac = [factorial(i) for i in range(max(L)+1)]
    choose = {k: [comb(k, j) for j in range(k+1)] for k in set(counts.values())}
    ways = 0
    for orient in product(*(range(counts[e]+1) for e in others)):
        H = [[0]*r for _ in range(r)]
        weight = 1 << sum(counts[e] for e in loops)
        for i, j in loops:
            H[i ^ 1][j] = counts[i, j]
        for (i, j), z in zip(others, orient):
            k = counts[i, j]
            H[i ^ 1][j], H[j ^ 1][i] = z, k-z
            weight *= choose[k][z]
        for (i, j), j_child in reversed(tree):
            k = counts[i, j]
            child = j if j_child else i
            need = L[child] - sum(row[child]+row[child ^ 1] for row in H)
            z = need if j_child else k-need
            if not 0 <= z <= k:
                break
            H[i ^ 1][j], H[j ^ 1][i] = z, k-z
            weight *= choose[k][z]
        else:
            m = list(map(sum, H))
            assert m == list(map(sum, zip(*H)))
            ways += weight*tree_count(H, m)*prod(fac[x-1] for x in m if x)
    assert ways % 2 == 0
    return Q(ways//2, prod(fac[x] for x in L[::2]))


def check_paths():
    a = {(0,0):1, (0,2):1, (1,2):1, (1,3):2, (3,3):1, (2,2):1}
    b = {(0,2):1, (1,2):1, (1,3):1, (0,3):1}
    tests = [a, b, {(0,1):3}, {(0,0):2,(1,1):2}, {(0,0):1,(1,1):1,(0,1):2},
             {(0,2):1,(1,4):1,(3,5):1}, {(0,2):2,(1,4):2,(3,5):2},
             {(0,2):1,(1,4):1,(3,5):1,(0,1):1,(2,3):1,(4,5):1}]
    for counts in tests:
        assert brute(counts) == best(counts)
    print(f"BEST equals brute force on {len(tests)} labelled cases.")
    for label, counts, scales in [('asymmetric',a,[1,5,21,101]),('periodic',b,[1,5,21,51])]:
        for k in scales:
            data = {ij:k*v for ij,v in counts.items()}
            _, P = path_data(data)
            n = sum(data.values())
            p = best(data)
            approx = sqrt(pi*float(prime(P))/(4*n))
            print(f"{label:10s} N={n:3d}  BEST={float(p):.9g}  asymptotic={approx:.9g}  ratio={float(p)/approx:.7f}")


def check_regular(name, edges):
    """Exact incidence, kernel, Gaussian and final determinant identities."""
    arcs = [a for i, j in edges for a in [(i, j), (j, i)]]
    degree = Counter(u for u,v in arcs)
    d, = set(degree.values())
    c, t = Q(1, d-1), Q(d-2, d)
    m = len(edges)
    # Incidence reversal is by edge index for multigraphs.
    P = [[c*int(v == x and j != (i ^ 1)) for j,(x,y) in enumerate(arcs)]
         for i,(u,v) in enumerate(arcs)]
    assert all(sum(row) == 1 for row in P)
    I = eye(2*m)
    minus, plus = add(I, P, -c), add(I, P, c)
    K = add([[x*(1-2*c) for x in row] for row in P],
            mul(mul(P, P), inverse(minus)), 2*c*(1-c))
    assert add(I, K, -1) == mul(mul(add(I, P, -1), plus), inverse(minus))
    assert prime(P) > 0 and prime(K) == t*prime(P)*det(plus)/det(minus)
    C = [[int(i == j) or c*c*int(u == x) for j,(x,y) in enumerate(arcs)]
         for i,(u,v) in enumerate(arcs)]
    R = [[int(i//2 == e) for e in range(m)] for i in range(2*m)]
    H = add(mul(list(zip(*R)), mul(inverse(C), R)), eye(m), -1)
    assert det(C)*det(H) == det(minus) > 0
    # Square the two-cover relative moment to avoid irrational square roots.
    ratio_squared = det(minus)*(prime(K)/(t*prime(P)))**2/(det(C)*det(H))
    assert ratio_squared == (det(plus)/det(minus))**2
    print(f"{name:12s} d={d}  identities exact, predicted relative second moment={float(det(plus)/det(minus)):.8g}")


if __name__ == '__main__':
    check_paths()
    for d in (3, 4, 5):
        check_regular('K'+str(d+1), list(combinations(range(d+1), 2)))
    for d in (3, 4):
        check_regular(f'K{d},{d}', [(i, d+j) for i in range(d) for j in range(d)])
    # Subdivide one edge in each K4 and join the two new vertices by a bridge.
    block = [e for e in combinations(range(4), 2) if e != (0,1)] + [(0,4),(1,4)]
    check_regular('cubic bridge', block + [(i+5,j+5) for i,j in block] + [(4,9)])
    check_regular('triple', [(0,1)]*3)
    check_regular('parallel K3', [(0,1),(1,2),(2,0)]*2)
