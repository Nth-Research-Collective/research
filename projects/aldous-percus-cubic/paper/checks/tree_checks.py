#!/usr/bin/env python3
"""Small exact checks for the deleted-row coordinates and exposure comparison.

All indices here start at zero.  A transcript fixes an arbitrary subset of
arrows, including possible loops.  Its domain and destinations need not avoid
the eventual root.  Probabilities are rational and are computed both by
enumeration of the complete maps and by contraction of revealed arrows.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod

if not __debug__:
    raise SystemExit("Run without -O so that assertions are enabled.")


def det(matrix):
    """Exact elimination, including the empty minor."""
    a = [list(map(F, row)) for row in matrix]
    value = F(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return F(0)
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        value *= a[j][j]
        for i in range(j + 1, len(a)):
            if a[i][j]:
                m = a[i][j] / a[j][j]
                for k in range(j, len(a)):
                    a[i][k] -= m * a[j][k]
    return value


def minor(matrix, root):
    return det([[x for j, x in enumerate(row) if j != root]
                for i, row in enumerate(matrix) if i != root])


def reaches(f, root):
    """Every vertex visits root, ignoring the arrow at root."""
    for v in range(len(f)):
        for _ in range(len(f)):
            if v == root:
                break
            v = f[v]
        else:
            return False
    return True


def check_coordinates(n):
    """One edge labelling per tree. Check all holes and all restored winners."""
    V = range(n)
    d = [i * (i + 2) for i in V]
    count = 0
    for parents in product(V, repeat=n - 1):
        if not reaches((0,) + parents, 0):
            continue
        edges = [(i, parents[i - 1]) for i in range(1, n)]
        u = [max(d[x], d[y]) + i + 1 for i, (x, y) in enumerate(edges)]
        rect = [[u[i] - d[j] if j in edge
                 else max(u[i] - d[j], 0) + 1 + i + j for j in V]
                for i, edge in enumerate(edges)]
        holes, optimum = [], []
        for hole in V:
            candidates = sorted((sum(rect[i][j] for i, j in enumerate(a)), a)
                                for a in permutations([v for v in V if v != hole]))
            assert len(candidates) == 1 or candidates[0][0] < candidates[1][0]
            cost, assignment = candidates[0]
            assert all(assignment[i] in edge for i, edge in enumerate(edges))
            assert cost == sum(u) - sum(d) + d[hole]
            holes.append(cost)
            optimum.append(assignment)
        assert [x - min(holes) for x in holes] == d
        for winner in V:
            height = d[winner] + 1
            last = [height - d[j] if j == winner
                    else max(height - d[j], 0) + n + j for j in V]
            costs = rect + [last]
            values = sorted((sum(costs[i][a[i]] for i in V), a)
                            for a in permutations(V))
            assert values[0][0] < values[1][0]
            assert values[0] == (sum(u) + height - sum(d), optimum[winner] + (winner,))
            jac = []
            for i, incident in enumerate(edges + [(winner,)]):
                for j in incident:
                    row = [0] * (2 * n - 1)
                    row[i] = 1
                    if j:
                        row[n + j - 1] = -1
                    jac.append(row)
            assert abs(det(jac)) == 1
            count += 1
    assert count == n ** (n - 1)
    return count


def contracted(P, revealed, root, p):
    """Return conditional success by deleting the root arrow and contracting."""
    V = range(len(P))
    terminal = [i for i in V if i == root or revealed[i] == -1]
    dest = []
    for i in V:
        seen = set()
        v = i
        while v not in terminal:
            if v in seen:
                return F(0)
            seen.add(v)
            v = revealed[v]
        dest.append(v)
    B = [[sum(P[i][v] for v in V if dest[v] == j) for j in terminal]
         for i in terminal]
    m = len(B)
    assert all(sum(row) == 1 for row in B)
    assert sum(min(row[j] for row in B) for j in range(m)) >= F(1, 10)
    mat = [[int(i == j) - B[i][j] for j in range(m)] for i in range(m)]
    cof = [minor(mat, j) for j in range(m)]
    assert sum(cof) <= 10
    for j in range(m):
        assert sum(cof[i] * B[i][j] for i in range(m)) == cof[j]
    q = cof[terminal.index(root)]
    assert q <= 10 * sum(p[i] for i in V if dest[i] == root)
    return q


def check_law(beta):
    """beta[i+1]/beta[i] encodes exp(-(i+1)*gap[i]); no floating point."""
    n = len(beta)
    V = range(n)
    b = beta + [F(0)]
    a = [sum((b[h] - b[h+1]) / (h+1) for h in range(i, n)) for i in V]
    W = [[a[max(i, j)] for j in V] for i in V]
    assert list(map(sum, W)) == beta and sum(a) == 1
    L = [[int(i == j) * beta[i] - W[i][j] for j in V] for i in V]
    Q = prod(beta) / n
    assert all(minor(L, j) == Q for j in V)
    assert factorial(n) * factorial(n-1) * Q == prod(
        (i+1) * (n-i-1) * (beta[i+1]/beta[i]) ** (n-i-1) for i in range(n-1))
    P = [[W[i][j] / beta[i] for j in V] for i in V]
    p = [a[i] / beta[i] for i in V]
    assert all(sum(row) == 1 for row in P)
    assert all(p[j] == max(P[i][j] for i in V) for j in V)
    assert all(P[i][j] >= F(1, 10 * (n // 2)) for i in V for j in range(n // 2))

    # Index every partial exposure by summing all full-map extensions.
    totals = {}
    for f in product(V, repeat=n):
        prob = prod(P[i][f[i]] for i in V)
        successes = [j for j in V if reaches(f, j)]
        for mask in range(1 << n):
            obs = tuple(f[i] if mask & (1 << i) else -1 for i in V)
            if obs not in totals:
                totals[obs] = [F(0)] * (n + 1)
            record = totals[obs]
            record[n] += prob
            for j in successes:
                record[j] += prob
    assert len(totals) == (n+1) ** n
    assert totals[(-1,) * n] == [x/n for x in beta] + [F(1)]
    for obs, record in totals.items():
        mass = record[n]
        assert mass == prod(P[i][obs[i]] for i in V if obs[i] != -1)
        likelihood = F(0)
        for j in V:
            q = contracted(P, obs, j, p)
            assert mass * q == record[j]
            likelihood += n * p[j] * q
        D = {i for i in V if obs[i] != -1} | (set(obs) - {-1})
        assert likelihood <= 10*n * (sum(x*x for x in p) + sum(p[i] for i in D)**2)
    return n**n, len(totals), n*len(totals)


def main():
    cases = maps = transcripts = root_tests = 0
    for n in (2, 3, 4):
        cases += check_coordinates(n)
        for beta in ([F(n-i, n) for i in range(n)], [F(3, 3+i) for i in range(n)]):
            M, T, R = check_law(beta)
            maps += M
            transcripts += T
            root_tests += R
    print(f"Tree coordinates OK: {cases} tree/winner pairs, n=2,3,4")
    print(f"Tree law OK: 6 rational profiles, {maps} complete maps")
    print(f"Contraction and likelihood OK: {transcripts} transcripts, {root_tests} root tests")


if __name__ == "__main__":
    main()
