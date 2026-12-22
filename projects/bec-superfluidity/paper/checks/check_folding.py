"""Proposition 3.1 (flow inequality) and the steps of its proof on random small graphs.  Standard library only.

Part 1. Hard core, 3 and 4 sites.  The doubled Hamiltonian is built directly in the folded basis {0, c, s, p}^n and diagonalised,
        without using that it is a tensor product.  We test: e^{-beta H} >= 0 elementwise; Q(A,A) = 2 Upsilon(A), where Upsilon comes
        from ONE copy in the original basis; the mixed-term identity for Q(A,B); Q(B,B) <= D; the final inequality (3.1).
Part 2. Soft bosons on a triangle; the two-copy averages are reduced to one-copy words.
"""
import math
import random
import sys
from itertools import product
from ed import System, dot, eigh

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
LOW = {("c", 1): 0, ("c", 3): 1, ("s", 2): 0, ("s", 3): 2}                    # annihilators of a hard site in the basis 0,c,s,p
UP = {(k, v): a for (k, a), v in LOW.items()}
MVAL, NVAL = (0, 1, -1, 0), (0, 1, 1, 2)


def graph(n):
    """Random connected graph with a cycle, hopping amplitudes, site energies."""
    pairs = [(x, y) for x in range(n) for y in range(x)]
    if n == 3:
        e = pairs
    else:
        cyc = [(1, 0), (2, 1), (3, 2), (3, 0)]
        e = cyc + [p for p in pairs if p not in cyc and random.random() < 0.5]
    return {p: random.uniform(0.2, 1.5) for p in e}, [random.uniform(-2, 2) for _ in range(n)]


def flow(n, bonds):
    """Random source-free flow: a random antisymmetric function minus its gradient part (solved by relaxation-free elimination)."""
    I = {p: random.gauss(0, 1) for p in bonds}
    # solve sum_y (I_xy - (f_x - f_y)) = 0 for f with f_0 = 0
    M = [[0.0] * n for _ in range(n)]
    r = [0.0] * n
    for (x, y), v in I.items():
        r[x] += v
        r[y] -= v
        M[x][x] += 1
        M[y][y] += 1
        M[x][y] -= 1
        M[y][x] -= 1
    f = [0.0] + solve([row[1:] for row in M[1:]], r[1:])
    return {(x, y): v - f[x] + f[y] for (x, y), v in I.items()}


def solve(M, r):
    n = len(r)
    M = [row[:] + [b] for row, b in zip(M, r)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(M[k][i]))
        M[i], M[p] = M[p], M[i]
        for k in range(n):
            if k != i:
                q = M[k][i] / M[i][i]
                M[k] = [a - q * b for a, b in zip(M[k], M[i])]
    return [M[i][n] / M[i][i] for i in range(n)]


def both(d):
    """Extend an antisymmetric function on oriented bonds to both orientations."""
    r = dict(d)
    r.update({(y, x): -v for (x, y), v in d.items()})
    return r


def folded(n, bonds, V, beta, A, Bfun):
    """Diagonalise the doubled system in the folded basis.  Bfun[(x, y)] = list of coefficients of m_u.  Returns Q_AA, Q_AB, Q_BB, D, min element."""
    states = {}
    for s in product(range(4), repeat=n):
        states.setdefault(sum(NVAL[a] for a in s), []).append(s)
    blocks = []
    for N, st in states.items():
        ix = {s: i for i, s in enumerate(st)}
        h = [[0.0] * len(st) for _ in st]
        ra, rb = [[] for _ in st], [[] for _ in st]                  # rows of Phi_A o P and Phi_B o P
        hops = []
        mv = [[MVAL[a] for a in s] for s in st]
        for j, s in enumerate(st):
            h[j][j] = sum(v * NVAL[a] for v, a in zip(V, s))
            for (x, y), a in A.items():
                t = bonds.get((x, y), bonds.get((y, x)))
                for ch, sg in (("c", 1), ("s", -1)):
                    if (ch, s[y]) in LOW and (ch, s[x]) in UP:
                        q = list(s)
                        q[y], q[x] = LOW[(ch, s[y])], UP[(ch, s[x])]
                        i = ix[tuple(q)]
                        h[i][j] -= t
                        bb = 0.5 * (dot(Bfun[(x, y)], mv[j]) + dot(Bfun[(x, y)], mv[i]))
                        ra[i].append((j, t * a))
                        rb[i].append((j, t * sg * bb))
                        hops.append((i, j, t, a, sg * bb))
        w, z = eigh(h)
        blocks.append((w, z, ra, rb, hops))
    e0 = min(min(b[0]) for b in blocks)
    Z = sum(math.exp(-beta * (e - e0)) for b in blocks for e in b[0])
    qaa = qab = cost = 0.0
    duh = [0.0, 0.0, 0.0]
    low = 1.0
    for w, z, ra, rb, hops in blocks:
        p = [math.exp(-beta * (e - e0)) / Z for e in w]
        cols = list(zip(*z))
        wc = [[pk * c for pk, c in zip(p, ci)] for ci in cols]
        rho = [[dot(a, b) for b in cols] for a in wc]
        low = min(low, min(map(min, rho)))
        for i, j, t, a, b in hops:
            qaa += rho[j][i] * t * a * a
            qab += rho[j][i] * t * a * b
            cost += rho[j][i] * t * b * b
        za = [[sum(v * zk[j] for j, v in r) for r in ra] for zk in z]
        zb = [[sum(v * zk[j] for j, v in r) for r in rb] for zk in z]
        for k in range(len(w)):
            for l in range(len(w)):
                de = beta * (w[l] - w[k])
                f = p[k] if abs(de) < 1e-9 else (p[k] - p[l]) / de
                x, y = dot(z[l], za[k]), dot(z[l], zb[k])
                duh[0] += beta * f * x * x
                duh[1] += beta * f * x * y
                duh[2] += beta * f * y * y
    return qaa - duh[0], qab - duh[1], cost - duh[2], cost, low


print("Part 1: hard core, doubled system in the folded basis")
worst = 1e9
for case, n in enumerate([3] * 6 + [4] * 6):
    bonds, V = graph(n)
    beta = random.uniform(0.3, 3.0)
    A = {p: random.gauss(0, 1) for p in bonds}
    Is = [flow(n, bonds) for _ in range(n)]
    S = System(n, bonds, V)
    wt = S.thermal(beta)
    G, _, _, _ = S.one_body(wt)
    ups = S.stiffness(A, G, wt, beta, 0.0)
    hG = [[0.5 if x == y else G[x][y] for y in range(n)] for x in range(n)]
    B = {}
    for x, y in bonds:
        c = [Is[u][(x, y)] / bonds[(x, y)] / (hG[x][u] * hG[y][u]) for u in range(n)]
        B[(x, y)], B[(y, x)] = c, [-v for v in c]
    qaa, qab, qbb, cost, low = folded(n, bonds, V, beta, both(A), B)
    rhs = 2 * sum(2 * A[p] * I[p] for I in Is for p in bonds)
    ratio = ups * cost / (2 * (rhs / 2) ** 2)
    # the same cost from one-copy words
    rho = S.rho(wt)
    cost1 = sum(t * (S.cost(rho, B[(x, y)], x, y) + S.cost(rho, B[(y, x)], y, x)) for (x, y), t in bonds.items())
    worst = min(worst, ratio)
    assert low > -1e-13, "e^{-beta H} has a negative element in the folded basis"
    assert abs(qaa - 2 * ups) < 1e-9 * (1 + abs(ups)), (qaa, 2 * ups)
    assert abs(qab - rhs) < 1e-9 * (1 + abs(rhs)), (qab, rhs)
    assert abs(cost - cost1) < 1e-9 * (1 + cost)
    assert -1e-10 < qbb <= cost + 1e-12 and qab ** 2 <= qaa * qbb * (1 + 1e-9) and ratio >= 1
    print("  n=%d beta=%.2f  |Q_AA-2Y| %.0e  |Q_AB-rhs| %.0e  ratio (3.1) %.3f" % (n, beta, abs(qaa - 2 * ups), abs(qab - rhs), ratio))
print("  all hold, smallest ratio %.3f" % worst)


def duhamel_E(S, wt, beta, A):
    """E[z][w] = Im (J_A, b+_z b_w) for one copy."""
    n = S.n
    E = [[0.0] * n for _ in range(n)]
    for (N, st, ix, w, z), p in zip(S.secs, wt):
        m = len(st)
        rows = [[] for _ in range(m)]
        ops = {}
        for x in range(n):
            for y in range(n):
                if x != y:
                    ops[(x, y)] = S.hop(st, ix, x, y, S.cap)
        for (x, y), a in A.items():
            t = S.bonds[(x, y)]
            for i, j, v in ops[(x, y)]:
                rows[i].append((j, t * a * v))
                rows[j].append((i, -t * a * v))                       # J_A = -i R, R real antisymmetric
        rz = [[sum(v * zk[j] for j, v in r) for r in rows] for zk in z]
        R = [[dot(zk, r) for r in rz] for zk in z]                    # R[k][l] = <k|R|l>
        for (x, y), op in ops.items():
            for k in range(m):
                for l in range(m):
                    de = beta * (w[l] - w[k])
                    f = p[k] if abs(de) < 1e-9 else (p[k] - p[l]) / de
                    if R[k][l]:
                        E[x][y] += -f * R[k][l] * sum(v * z[l][i] * z[k][j] for i, j, v in op)
    return E


print("Part 2: soft bosons on a triangle, one-copy reduction")
for U, beta, mu, nmax in ((2.0, 1.0, -0.6, 7), (6.0, 1.2, 0.3, 6), (1.0, 0.8, -1.5, 8)):
    n = 3
    bonds = {p: random.uniform(0.3, 0.9) for p in ((1, 0), (2, 1), (2, 0))}
    V = [random.uniform(-0.3, 0.3) - mu for _ in range(n)]
    A = {p: random.gauss(0, 1) for p in bonds}
    S = System(n, bonds, V, U=U, nmax=nmax)
    wt = S.thermal(beta)
    G, _, _, _ = S.one_body(wt)
    ups = S.stiffness(A, G, wt, beta, 0.0)
    hG = [[G[x][y] + (0.5 if x == y else 0.0) for y in range(n)] for x in range(n)]
    Is = [flow(n, bonds) for _ in range(n)]
    B = {}
    for x, y in bonds:
        c = [Is[u][(x, y)] / bonds[(x, y)] / (hG[x][u] * hG[y][u]) for u in range(n)]
        B[(x, y)], B[(y, x)] = c, [-v for v in c]
    rho = S.rho(wt)
    cost = sum(t * (S.cost(rho, B[(x, y)], x, y) + S.cost(rho, B[(y, x)], y, x)) for (x, y), t in bonds.items())
    E = duhamel_E(S, wt, beta, A)
    cross = sum(I[(x, y)] * (E[u][y] / hG[y][u] - E[u][x] / hG[x][u]) * 2 for u, I in enumerate(Is) for x, y in bonds)
    size = sum(abs(I[(x, y)]) * (abs(E[u][y] / hG[y][u]) + abs(E[u][x] / hG[x][u])) * 2 for u, I in enumerate(Is) for x, y in bonds)
    rhs = sum(2 * A[p] * I[p] for I in Is for p in bonds)
    ratio = ups * cost / (2 * rhs ** 2)
    tail = sum(wt[-1])
    assert ratio >= 1 and abs(cross) < 1e-10 * (1 + size)
    print("  U=%.0f beta=%.1f  weight of N=%d: %.0e  Duhamel cross term %.0e (terms of size %.0e)  ratio (3.1) %.3f" % (U, beta, nmax, tail, abs(cross), size, ratio))

print("ALL FOLDING CHECKS PASSED")
