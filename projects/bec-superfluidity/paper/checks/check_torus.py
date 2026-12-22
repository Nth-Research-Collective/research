"""The statements of Sections 4 and 5 of the paper on small tori.  Standard library only.

usage: check_torus.py hard | grid | soft
hard: hard-core rings of 3 to 8 sites;  grid: the hard-core 3 x 3 torus;  soft: soft-core rings of 3 to 5 sites.
Tested: monotonicity (Lemma 4.1), the product inequalities (Lemma 4.2), the line bound (4.2), Theorem 1, and from Section 5.3
n_s >= 4/T(M_w), the cost bound (5.2), and T(M_w) <= kappa^{-4} T(M_0).
"""
import math
import sys
from ed import System, torus

mode = sys.argv[1] if len(sys.argv) > 1 else "hard"
EPS = 1e-10
stat = {"monotone": 1e9, "griffiths": 1e9, "line": 1e9, "4/T": 1e9, "cost (5.2)": 1e9, "T ratio": 1e9}
count = 0
log_gap = [1e9]


def note(name, ratio):
    assert ratio >= 1 - EPS, (name, ratio)
    stat[name] = min(stat[name], ratio)


def run(dims, U, nmax, params):
    global count
    sites, ix, bonds = torus(dims, 1.0)
    n, d, L = len(sites), len(dims), dims[0]
    S = System(n, bonds, [0.0] * n, U=U, nmax=nmax)
    J = L // 2
    ks = [0] if d == 1 else range(dims[1] // 2 + 1)
    prof = {k: {(x, y): (math.cos(2 * math.pi * k * sites[y][1] / dims[1]) if d == 2 else 1.0)
                for x, y in bonds if (sites[x][0] - sites[y][0]) % L == 1 and sites[x][1:] == sites[y][1:]} for k in ks}
    sq = {k: S.current_squares(prof[k]) for k in ks}
    for beta, mu in params:
        wt = S.thermal(beta, mu)
        G, GN, n2, D = S.one_body(wt)
        g = {s: G[0][ix[s]] for s in sites}
        tail = 0.0 if U is None else sum(wt[-1])
        rho, n0 = G[0][0], sum(G[0]) / n
        # Lemma 4.1
        for s in sites:
            for a in range(d):
                if s[a] + 1 <= dims[a] // 2:
                    r = s[:a] + (s[a] + 1,) + s[a + 1:]
                    note("monotone", g[s] / g[r])
        # Lemma 4.2
        for y in range(1, n):
            for u in range(1, n):
                if u != y:
                    if U is None:
                        note("griffiths", G[0][y] / (G[0][u] * G[u][y]))
                    note("griffiths", (D[0][y][u] + rho * G[0][y]) / (G[0][u] * G[u][y]))
        e1 = ix[(1,) + (0,) * (d - 1)]
        gs = G[0][ix[(J,) + (0,) * (d - 1)]]
        ns = {k: S.stiffness(prof[k], G, wt, beta, mu, sq[k]) / (2 * sum(v * v for v in prof[k].values())) for k in ks}
        hG = [[(0.5 if U is None else rho + 0.5) if x == y else G[x][y] for y in range(n)] for x in range(n)]
        R = S.rho(wt)
        w = [1.0 / (hG[0][u] * hG[e1][u]) / n for u in range(n)]
        T = 2 * S.cost(R, w, e1, 0)                                         # both orientations contribute equally
        Tbar = 2 * S.cost(R, [1.0 / n] * n, e1, 0)
        kap = min(map(min, hG))
        b3 = 8 / n * sum(GN[0][r] / n * G[0][r] for r in range(n)) + 4 / n * (GN[0][0] / n + rho ** 2) + (4 * rho / n ** 2 if U is None else 0.0)
        note("cost (5.2)", b3 / Tbar)
        note("T ratio", Tbar / kap ** 4 / T)
        for k in ks:
            note("4/T", ns[k] * T / 4)
            if U is None:
                note("line", ns[k] * G[0][e1] / gs ** 4)
                if n0 > 1 / L:
                    gap = math.log(ns[k]) - math.log(2) + 8 / (n0 - 1 / L)      # logarithms, since the bound can underflow
                    assert gap >= 0, ("theorem 1", gap)
                    log_gap[0] = min(log_gap[0], gap)
        count += 1
        print("  %-7s U=%-4s beta=%-4g mu=%-5g rho=%.3f n0=%.3f  n_s=%s  4/T=%.4f%s" % (
            "x".join(map(str, dims)), "inf" if U is None else "%g" % U, beta, mu, rho, n0, " ".join("%.4f" % ns[k] for k in ks), 4 / T,
            "" if U is None else "  weight of N=%d: %.0e" % (nmax, tail)))


if mode == "hard":
    for L in (3, 4, 5, 6, 7, 8):
        run((L,), None, None, [(b, m) for b in (0.5, 2.0, 8.0, 40.0) for m in (-1.3, 0.0, 0.6)])
elif mode == "grid":
    run((3, 3), None, None, [(b, m) for b in (0.4, 1.5, 4.0, 20.0) for m in (-2.0, -0.7, 0.0, 1.1)])
else:
    run((3,), 1.0, 10, [(0.7, -2.6), (1.5, -2.2), (3.0, -1.8)])
    run((3,), 5.0, 7, [(1.0, -1.0), (3.0, 0.3), (10.0, 1.5)])
    run((4,), 4.0, 7, [(1.0, -1.6), (2.5, -0.8), (10.0, 0.2)])
    run((5,), 8.0, 6, [(1.0, -1.9), (3.0, -1.0), (10.0, 0.0)])
print("%d parameter sets; smallest ratios (left side / right side, must be >= 1):" % count)
for k, v in stat.items():
    if v < 1e9:
        print("  %-10s %.6f" % (k, v))
if log_gap[0] < 1e9:
    print("  Theorem 1: log(n_s / bound) >= %.2f in all cases with n0 > 1/L" % log_gap[0])
print("ALL TORUS CHECKS PASSED (%s)" % mode)
