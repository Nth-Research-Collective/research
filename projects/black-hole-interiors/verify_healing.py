#!/usr/bin/env python3
"""Verification script for "Black-hole singularities can be healed by matter of positive energy".

Standard library only, one CPU core, no input files, no network.
Run:  python3 verify_healing.py            (all checks, well under a minute)

Exact checks use fractions.Fraction, so an identity that is reported as checked
holds exactly at the sampled 2-jets.  Two-jets are what matters: the Ricci tensor
at a point depends only on the 2-jet of the metric there.

Part 10 uses floating point fields.  It evaluates two explicit healed interiors
at sample points and then certifies the energy conditions for the resulting
matrices in exact arithmetic (S-lemma).  Part 11 follows one null geodesic in the
second of them.  Both parts illustrate the theorems; no proof in the paper uses them.
"""
from fractions import Fraction as Fr
import math
import random
import sys
import time

RESULTS = []


def report(name, ok, extra=""):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name + (("   " + extra) if extra else ""))


# ----------------------------------------------------------------------
# exact 2-jets in three variables and brute-force curvature
# ----------------------------------------------------------------------
class J3:
    """value, gradient, hessian in three variables, exact"""
    __slots__ = ("v", "g", "h")

    def __init__(s, v, g=None, h=None):
        s.v = Fr(v)
        s.g = g if g is not None else [Fr(0)] * 3
        s.h = h if h is not None else [[Fr(0)] * 3 for _ in range(3)]

    def __add__(s, o):
        o = o if isinstance(o, J3) else J3(o)
        return J3(s.v + o.v, [a + b for a, b in zip(s.g, o.g)],
                  [[s.h[i][j] + o.h[i][j] for j in range(3)] for i in range(3)])
    __radd__ = __add__

    def __neg__(s):
        return J3(-s.v, [-a for a in s.g], [[-a for a in r] for r in s.h])

    def __sub__(s, o):
        return s + (-(o if isinstance(o, J3) else J3(o)))

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        o = o if isinstance(o, J3) else J3(o)
        return J3(s.v * o.v, [s.v * o.g[i] + s.g[i] * o.v for i in range(3)],
                  [[s.v * o.h[i][j] + s.h[i][j] * o.v + s.g[i] * o.g[j] + s.g[j] * o.g[i]
                    for j in range(3)] for i in range(3)])
    __rmul__ = __mul__

    def inv(s):
        a, b, c = 1 / s.v, -1 / s.v ** 2, 2 / s.v ** 3
        return J3(a, [b * x for x in s.g],
                  [[b * s.h[i][j] + c * s.g[i] * s.g[j] for j in range(3)] for i in range(3)])


def matinv(m):
    n = len(m)
    a = [list(m[i]) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        q = a[c][c]
        a[c] = [x / q for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                q = a[r][c]
                a[r] = [x - q * y for x, y in zip(a[r], a[c])]
    return [r[n:] for r in a]


def curvature(G, off, riemann=False):
    """G: n x n matrix of J3.  Coordinate mu >= off is variable mu-off, the others are ignorable."""
    n = len(G)
    R = range(n)
    Z = Fr(0)
    g = [[G[i][j].v for j in R] for i in R]
    d = [[[G[i][j].g[k - off] if k >= off else Z for j in R] for i in R] for k in R]
    dd = [[[[G[i][j].h[k - off][l - off] if k >= off and l >= off else Z for j in R]
            for i in R] for l in R] for k in R]
    gi = matinv(g)
    dgi = [[[-sum(gi[i][a] * d[k][a][b] * gi[b][j] for a in R for b in R) for j in R] for i in R] for k in R]
    low = [[[(d[i][l][j] + d[j][l][i] - d[l][i][j]) / 2 for j in R] for i in R] for l in R]
    dlow = [[[[(dd[k][i][l][j] + dd[k][j][l][i] - dd[k][l][i][j]) / 2 for j in R] for i in R]
             for l in R] for k in R]
    Ga = [[[sum(gi[m][l] * low[l][i][j] for l in R) for j in R] for i in R] for m in R]
    dGa = [[[[sum(dgi[k][m][l] * low[l][i][j] + gi[m][l] * dlow[k][l][i][j] for l in R)
              for j in R] for i in R] for m in R] for k in R]
    if riemann:                                     # R^m_{j k l}
        Rm = [[[[dGa[k][m][l][j] - dGa[l][m][k][j]
                 + sum(Ga[m][k][a] * Ga[a][l][j] - Ga[m][l][a] * Ga[a][k][j] for a in R)
                 for l in R] for k in R] for j in R] for m in R]
        return g, gi, Rm
    Ric = [[sum(dGa[m][m][i][j] - dGa[j][m][i][m] for m in R)
            + sum(Ga[m][m][l] * Ga[l][i][j] - Ga[m][j][l] * Ga[l][i][m] for m in R for l in R)
            for j in R] for i in R]
    return g, gi, Ga, Ric


def rnd(rng, lo=-3, hi=3, den=7):
    return Fr(rng.randint(lo * den, hi * den), den)


def random_jet(rng, v=None):
    h = [[Fr(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            h[i][j] = h[j][i] = rnd(rng)
    return J3(rnd(rng) if v is None else v, [rnd(rng) for _ in range(3)], h)


def random_metric3(rng):
    h = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            h[i][j] = h[j][i] = random_jet(rng, Fr(rng.randint(20, 30), 7) if i == j else Fr(rng.randint(-5, 5), 7))
    return h


def stationary4(f, w, h):
    f2 = f * f
    G = [[None] * 4 for _ in range(4)]
    G[0][0] = -f2
    for i in range(3):
        G[0][i + 1] = G[i + 1][0] = -(f2 * w[i])
        for j in range(3):
            G[i + 1][j + 1] = h[i][j] - f2 * w[i] * w[j]
    return G


def horizontal(Ric4, f, w):
    """components R(u,u), R(u,X_j), R(X_i,X_j), u = d_t/f, X_i = d_i - w_i d_t"""
    N = range(3)
    uu = Ric4[0][0] / f.v ** 2
    ux = [(Ric4[0][j + 1] - w[j].v * Ric4[0][0]) / f.v for j in N]
    xx = [[Ric4[i + 1][j + 1] - w[i].v * Ric4[0][j + 1] - w[j].v * Ric4[i + 1][0] + w[i].v * w[j].v * Ric4[0][0]
           for j in N] for i in N]
    return uu, ux, xx


# ----------------------------------------------------------------------
print("1. Ricci tensor of g = -f^2 (dt+w)^2 + h  (Lemma 2.1), brute force in 4D, exact")
# ----------------------------------------------------------------------
def test_reduction(rng):
    N = range(3)
    f = random_jet(rng, Fr(rng.randint(5, 20), 7))
    w = [random_jet(rng) for _ in N]
    h = random_metric3(rng)
    uu, ux, xx = horizontal(curvature(stationary4(f, w, h), 1)[3], f, w)
    _, hi, Gh, Rich = curvature(h, 0)
    F = [[w[j].g[i] - w[i].g[j] for j in N] for i in N]
    dF = [[[w[j].h[k][i] - w[i].h[k][j] for j in N] for i in N] for k in N]
    hess = [[f.h[i][j] - sum(Gh[m][i][j] * f.g[m] for m in N) for j in N] for i in N]
    lap = sum(hi[i][j] * hess[i][j] for i in N for j in N)
    FF = [[sum(F[i][a] * hi[a][b] * F[j][b] for a in N for b in N) for j in N] for i in N]
    F2 = sum(hi[i][j] * FF[i][j] for i in N for j in N)
    ok = uu == lap / f.v + f.v ** 2 * F2 / 4
    ok &= all(xx[i][j] == Rich[i][j] - hess[i][j] / f.v + f.v ** 2 / 2 * FF[i][j] for i in N for j in N)
    for j in N:
        div = Fr(0)
        for i in N:
            for k in N:
                cov = dF[k][i][j] - sum(Gh[m][k][i] * F[m][j] + Gh[m][k][j] * F[i][m] for m in N)
                div += hi[i][k] * (f.v ** 3 * cov + 3 * f.v ** 2 * f.g[k] * F[i][j])
        ok &= ux[j] == div / (2 * f.v ** 2)
    return ok


t0 = time.time()
rng = random.Random(20261221)
report("Lemma 2.1 at 25 random 2-jets (f, w, h generic)", all(test_reduction(rng) for _ in range(25)))


# ----------------------------------------------------------------------
print("2. The energy cone C (Lemma 2.2), exact certificates")
# ----------------------------------------------------------------------
ETA = [-1, 1, 1, 1]


def psd(A, strict=False, tol=0):
    """positive (semi)definiteness by symmetric elimination; exact when the entries are Fractions"""
    A = [list(r) for r in A]
    n = len(A)
    for c in range(n):
        p = A[c][c]
        if p < 0 or (strict and p <= tol):
            return False
        if p == 0:
            if any(A[c][j] != 0 for j in range(c, n)):
                return False
            continue
        for i in range(c + 1, n):
            q = A[i][c] / p
            for j in range(c, n):
                A[i][j] -= q * A[c][j]
    return True


def einstein(R):
    s = -R[0][0] + R[1][1] + R[2][2] + R[3][3]
    return [[R[i][j] - (s * ETA[i] / 2 if i == j else 0) for j in range(4)] for i in range(4)]


def sec_with(R, lam, strict=False):
    """R + lam*eta >= 0 with lam >= 0 implies R(v,v) >= 0 for every causal v (S-lemma)"""
    return lam >= 0 and psd([[R[i][j] + (lam * ETA[i] if i == j else 0) for j in range(4)] for i in range(4)], strict)


def dec_with(R, mu, strict=False):
    """G00 > 0 and mu*eta - G eta G >= 0 (mu >= 0): v -> -G(v,.) maps the causal cone into itself"""
    G = einstein(R)
    if G[0][0] <= 0 or mu < 0:
        return False
    M = [[(mu * ETA[i] if i == j else 0) - sum(G[i][k] * ETA[k] * G[k][j] for k in range(4)) for j in range(4)]
         for i in range(4)]
    return psd(M, strict)


def certificate(R, strict=False, steps=20, middle=False):
    """search lam, mu on a grid; returns (lam, mu) or None.  Works for floats and Fractions.
    The feasible multipliers form intervals (the conditions are convex in lam and in mu), so
    middle=True returns interior points of them, which are safe to re-check exactly."""
    G = einstein(R)
    top = G[0][0] ** 2 - sum(G[0][k] ** 2 for k in (1, 2, 3))
    out = []
    for test, grid in ((sec_with, [R[0][0] * i / steps for i in range(steps)]),
                       (dec_with, [top * i / (2 * steps) for i in range(1, 2 * steps)])):
        hits = []
        for x in grid:
            if test(R, x, strict):
                hits.append(x)
                if not middle:
                    break
            elif hits:
                break
        if not hits:
            return None
        out.append((hits[0] + hits[-1]) / 2)
    return tuple(out)


ID = [[Fr(int(i == j)) for j in range(4)] for i in range(4)]
report("G(Id) = 2 e0 e0", einstein(ID) == [[Fr(2 if i == j == 0 else 0) for j in range(4)] for i in range(4)])
# E ranges over the cube |E_ab| <= 1, whose extreme points are the 2^10 symmetric sign matrices; C is convex
cnt = 0
pairs = [(i, j) for i in range(4) for j in range(i, 4)]
for bits in range(1024):
    R = [[Fr(6 * int(i == j)) for j in range(4)] for i in range(4)]
    for b, (i, j) in enumerate(pairs):
        e = 1 if bits >> b & 1 else -1
        R[i][j] += e
        if i != j:
            R[j][i] += e
    cnt += certificate(R) is not None
report("|E_ab|<=1  =>  E + 6 Id in C  (all 1024 extreme points)", cnt == 1024)


def Qform(B):
    b2 = sum(x * x for x in B)
    M = [[Fr(0)] * 4 for _ in range(4)]
    M[0][0] = Fr(b2) / 2
    for i in range(3):
        for j in range(3):
            M[i + 1][j + 1] = ((b2 if i == j else 0) - Fr(B[i] * B[j])) / 2
    return M


ok = True
for _ in range(200):
    B = [rnd(rng) for _ in range(3)]
    b2 = sum(x * x for x in B)
    M = Qform(B)
    N = [[M[i][j] - (b2 / 4 if i == j else 0) for j in range(4)] for i in range(4)]
    ok &= sec_with(N, b2 / 4)                      # lam = |B|^2/4
    if b2:
        ok &= dec_with(N, b2 * b2 / 16)            # mu = |B|^4/16
    # Einstein tensor of Q(B) = dust of density |B|^2/2 plus Maxwell stress of the magnetic field B/2
    b = [x / 2 for x in B]
    G = einstein(M)
    T = [[Fr(0)] * 4 for _ in range(4)]
    T[0][0] = b2 / 2 + b2 / 4
    for i in range(3):
        for j in range(3):
            T[i + 1][j + 1] = (b2 / 4 if i == j else 0) - 2 * b[i] * b[j]
    ok &= G == T
report("Q(B) - |B|^2/4 Id in C, and G[Q(B)] = dust |B|^2/2 + Maxwell(B/2)  (200 random B)", ok)
ok = True
for _ in range(100):
    A, B = [rnd(rng) for _ in range(3)], [rnd(rng) for _ in range(3)]
    S = Qform([x + y for x, y in zip(A, B)])
    QA, QB = Qform(A), Qform(B)
    bound = 4 * sum(x * x for x in A) * sum(x * x for x in B)
    ok &= all((S[i][j] - QA[i][j] - QB[i][j]) ** 2 <= bound for i in range(4) for j in range(4))
report("cross terms |Q(A+B)-Q(A)-Q(B)| <= 2|A||B| entrywise (100 random pairs)", ok)


# ----------------------------------------------------------------------
print("3. Static perturbation f0(1+phi), (1-phi)^2 h0 (Lemma 2.3) and the star interior")
# ----------------------------------------------------------------------
ok = True
for _ in range(12):
    N = range(3)
    f0 = random_jet(rng, Fr(rng.randint(5, 20), 7))
    w = [random_jet(rng) for _ in N]
    h0 = random_metric3(rng)
    ph = random_jet(rng, Fr(0))
    ph.g = [Fr(0)] * 3                               # phi = 0, d phi = 0, arbitrary Hessian
    uu0, ux0, xx0 = horizontal(curvature(stationary4(f0, w, h0), 1)[3], f0, w)
    f1 = f0 * (ph + 1)
    c = (1 - ph) * (1 - ph)
    h1 = [[c * h0[i][j] for j in N] for i in N]
    uu1, ux1, xx1 = horizontal(curvature(stationary4(f1, w, h1), 1)[3], f1, w)
    hi = matinv([[h0[i][j].v for j in N] for i in N])
    lap = sum(hi[i][j] * ph.h[i][j] for i in N for j in N)
    ok &= uu1 - uu0 == lap and ux1 == ux0
    ok &= all(xx1[i][j] - xx0[i][j] == lap * h0[i][j].v for i in N for j in N)
report("Ric(g_phi) - Ric(g_0) = (Lap phi) Id where phi = d phi = 0 (12 random jets)", ok)


def star(eta, x):
    X = [J3(x[i], [Fr(int(i == j)) for j in range(3)]) for i in range(3)]
    psi = X[0] * X[0] + X[1] * X[1] + X[2] * X[2]
    f = 1 + eta * psi
    c = (1 - eta * psi) * (1 - eta * psi)
    h = [[c if i == j else J3(0) for j in range(3)] for i in range(3)]
    w = [J3(0)] * 3
    uu, ux, xx = horizontal(curvature(stationary4(f, w, h), 1)[3], f, w)
    c = c.v
    return [[uu, 0, 0, 0]] + [[Fr(0)] + [xx[i][j] / c for j in range(3)] for i in range(3)]


ok = True
worst = Fr(0)
for eta in (Fr(1, 10 ** 4), Fr(1, 10 ** 6)):
    for x in ((Fr(1, 3), Fr(2, 7), Fr(-1, 5)), (Fr(4), Fr(-1), Fr(1, 2)), (Fr(0), Fr(0), Fr(0)), (Fr(2), Fr(3), Fr(3))):
        R = star(eta, x)
        dev = max(abs(R[i][j] - (6 * eta if i == j else 0)) for i in range(4) for j in range(4)) / eta ** 2
        worst = max(worst, dev)
        ok &= certificate(R, strict=True) is not None
report("star interior: Ric = 6 eta Id + O(eta^2), strictly inside C (|x| <= 4.7)", ok,
       "max |Ric-6 eta Id|/eta^2 = %.1f" % float(worst))


# ----------------------------------------------------------------------
print("4. Corner smoothing (Lemma 6.1): coefficient of the second normal derivative")
# ----------------------------------------------------------------------
ok = True
for _ in range(10):
    # g = dn^2 + gamma_ij(n,x) dx^i dx^j ; coordinates (n, x1, x2, x3); variables used: n, x1, x2 (generic enough)
    gam = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            v = [Fr(-20, 7), Fr(22, 7), Fr(25, 7)][i] if i == j else Fr(rng.randint(-5, 5), 7)
            gam[i][j] = gam[j][i] = random_jet(rng, v)
    D = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            D[i][j] = D[j][i] = rnd(rng)

    def four(extra):
        G = [[J3(0)] * 4 for _ in range(4)]
        G[0][0] = J3(1)
        for i in range(3):
            for j in range(3):
                q = gam[i][j]
                H = [list(r) for r in q.h]
                if extra:
                    H[0][0] += D[i][j]
                G[i + 1][j + 1] = J3(q.v, list(q.g), H)
        # variables: n, x1, x2 ; x3 ignorable -> reorder coordinates as (x3, n, x1, x2)
        perm = [3, 0, 1, 2]
        return [[G[a][b] for b in perm] for a in perm]
    A = curvature(four(False), 1)[3]
    B = curvature(four(True), 1)[3]
    gi = matinv([[gam[i][j].v for j in range(3)] for i in range(3)])
    tr = sum(gi[i][j] * D[i][j] for i in range(3) for j in range(3))
    pos = {3: 0, 0: 1, 1: 2, 2: 3}
    for a in range(4):
        for b in range(4):
            diff = B[pos[a]][pos[b]] - A[pos[a]][pos[b]]
            want = -tr / 2 if a == b == 0 else (0 if a == 0 or b == 0 else -D[a - 1][b - 1] / 2)
            ok &= diff == want
report("Ric gains -D_ij/2 and -tr D/2 (nn) when gamma'' gains D (10 random jets)", ok)
# surface stress diag(sigma; 0, p, p): interior of C iff sigma>0 and -1/2 < p/sigma < 1
ok = True
for num in range(-60, 121):
    kap = Fr(num, 100)
    tr = -1 + 2 * kap
    R = [[Fr(0)] * 4 for _ in range(4)]              # Ricci/(8 pi sigma), order (tau, n, th, ph)
    for i, t in enumerate((Fr(1), Fr(0), kap, kap)):
        R[i][i] = t - tr * ETA[i] / 2
    inside = certificate(R, strict=True, steps=400) is not None
    ok &= inside == (Fr(-1, 2) < kap < 1)
report("diag(sigma;0,p,p) is strictly inside C exactly for -1/2 < p/sigma < 1 (grid 1/100)", ok)


# ----------------------------------------------------------------------
# two-variable jets (value, d1, d2, d11, d12, d22) over any number type
# ----------------------------------------------------------------------
class J2:
    __slots__ = ("c",)

    def __init__(s, c):
        s.c = c

    @staticmethod
    def const(a):
        z = a * 0
        return J2((a, z, z, z, z, z))

    def __add__(s, o):
        if not isinstance(o, J2):
            return J2((s.c[0] + o,) + s.c[1:])
        return J2(tuple(a + b for a, b in zip(s.c, o.c)))
    __radd__ = __add__

    def __neg__(s):
        return J2(tuple(-a for a in s.c))

    def __sub__(s, o):
        return s + (-o)

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        if not isinstance(o, J2):
            return J2(tuple(a * o for a in s.c))
        a, ax, ay, axx, axy, ayy = s.c
        b, bx, by, bxx, bxy, byy = o.c
        return J2((a * b, ax * b + a * bx, ay * b + a * by, axx * b + 2 * ax * bx + a * bxx,
                   axy * b + ax * by + ay * bx + a * bxy, ayy * b + 2 * ay * by + a * byy))
    __rmul__ = __mul__

    def fn(s, f0, f1, f2):
        a, ax, ay, axx, axy, ayy = s.c
        return J2((f0, f1 * ax, f1 * ay, f2 * ax * ax + f1 * axx, f2 * ax * ay + f1 * axy, f2 * ay * ay + f1 * ayy))

    def inv(s):
        a = s.c[0]
        return s.fn(1 / a, -1 / a ** 2, 2 / a ** 3)

    def exp(s):
        e = math.exp(s.c[0])
        return s.fn(e, e, e)

    def log(s):
        a = s.c[0]
        return s.fn(math.log(a), 1 / a, -1 / a ** 2)

    def sqrt(s):
        r = math.sqrt(s.c[0])
        return s.fn(r, 0.5 / r, -0.25 / r ** 3)

    def sin(s):
        a = s.c[0]
        return s.fn(math.sin(a), math.cos(a), -math.sin(a))

    def cos(s):
        a = s.c[0]
        return s.fn(math.cos(a), -math.sin(a), -math.cos(a))

    def sinh(s):
        a = s.c[0]
        return s.fn(math.sinh(a), math.cosh(a), math.sinh(a))

    def cosh(s):
        a = s.c[0]
        return s.fn(math.cosh(a), math.sinh(a), math.cosh(a))


def ricci_axi(f, E, b, al, T):
    """g = -f^2 (dt + w)^2 + E (dX^2+dy^2) + b^2 dphi^2 with F = dw = d(al)^dphi + T dX^dy.
    Returns [R(u,u)], [R(u,.)], [R(.,.)] on the horizontal lifts of d_X, d_y, d_phi (no square roots)."""
    F, fx, fy, fxx, fxy, fyy = f.c
    bb, bx, by, bxx, bxy, byy = b.c
    e = E.c[0]
    m1, m2 = E.c[1] / (2 * e), E.c[2] / (2 * e)       # gradient of mu, E = e^{2 mu}
    lapmu = (E.c[3] + E.c[5]) / (2 * e) - (E.c[1] ** 2 + E.c[2] ** 2) / (2 * e * e)

    def hess(q1, q2, q11, q12, q22):
        return (q11 - m1 * q1 + m2 * q2, q12 - m2 * q1 - m1 * q2, q22 + m1 * q1 - m2 * q2,
                bb * (bx * q1 + by * q2) / e)
    Hf = hess(fx, fy, fxx, fxy, fyy)
    lapf = (Hf[0] + Hf[2]) / e + Hf[3] / bb ** 2
    Hb = hess(bx, by, bxx, bxy, byy)
    Rich = [[-lapmu - Hb[0] / bb, -Hb[1] / bb, 0], [-Hb[1] / bb, -lapmu - Hb[2] / bb, 0],
            [0, 0, -bb * (Hb[0] + Hb[2]) / e]]
    He = [[Hf[0], Hf[1], 0], [Hf[1], Hf[2], 0], [0, 0, Hf[3]]]
    a1, a2 = al.c[1], al.c[2]
    t = T.c[0]
    FX = [[0, t, a1], [-t, 0, a2], [-a1, -a2, 0]]
    gi = [1 / e, 1 / e, 1 / bb ** 2]
    FF = [[sum(FX[i][k] * FX[j][k] * gi[k] for k in range(3)) for j in range(3)] for i in range(3)]
    F2 = sum(FF[i][i] * gi[i] for i in range(3))
    uu = lapf / F + F * F * F2 / 4
    xx = [[Rich[i][j] - He[i][j] / F + F * F / 2 * FF[i][j] for j in range(3)] for i in range(3)]
    f3 = f * f * f
    P = f3 * b.inv()
    qphi = bb * (P.c[0] * (al.c[3] + al.c[5]) + P.c[1] * a1 + P.c[2] * a2) / e / (2 * F * F)
    S = f3 * b * T * E.inv()
    ux = [-S.c[2] / bb / (2 * F * F), S.c[1] / bb / (2 * F * F), qphi]
    return uu, ux, xx


# ----------------------------------------------------------------------
print("5. Axisymmetric form, including eq. (3.1) for R_{0 phi}: brute force in 4D, exact")
# ----------------------------------------------------------------------
def rj2(rng, v=None):
    return J2(tuple([rnd(rng) if v is None else v] + [rnd(rng) for _ in range(5)]))


def lift(j, order=(0, 1)):
    v, a, b, aa, ab, bb = j.c
    return J3(v, [a, b, Fr(0)], [[aa, ab, Fr(0)], [ab, bb, Fr(0)], [Fr(0)] * 3])


ok = True
for _ in range(20):
    f, E, b = rj2(rng, Fr(rng.randint(5, 20), 7)), rj2(rng, Fr(rng.randint(8, 20), 7)), rj2(rng, Fr(rng.randint(8, 20), 7))
    al = rj2(rng)
    w1, w2 = rj2(rng), rj2(rng)                      # w = al dphi + w1 dX + w2 dy
    # curl of (w1,w2): only first derivatives of T are used, and they need 2-jets of w1,w2
    T = J2((w2.c[1] - w1.c[2], w2.c[3] - w1.c[4], w2.c[4] - w1.c[5], Fr(0), Fr(0), Fr(0)))
    F, A_, W1, W2, EE, BB = map(lift, (f, al, w1, w2, E, b))
    f2 = F * F
    z = J3(0)
    # coordinates (t, phi, X, y)
    w = [A_, W1, W2]
    h = [[BB * BB, z, z], [z, EE, z], [z, z, EE]]
    G = [[None] * 4 for _ in range(4)]
    G[0][0] = -f2
    for i in range(3):
        G[0][i + 1] = G[i + 1][0] = -(f2 * w[i])
        for j in range(3):
            G[i + 1][j + 1] = h[i][j] - f2 * w[i] * w[j]
    uu, ux, xx = horizontal(curvature(G, 2)[3], F, w)
    Uu, Ux, Xx = ricci_axi(f, E, b, al, T)
    p = [1, 2, 0]                                    # (X,y,phi) -> index in (phi,X,y)
    ok &= uu == Uu and all(ux[p[i]] == Ux[i] for i in range(3))
    ok &= all(xx[p[i]][p[j]] == Xx[i][j] for i in range(3) for j in range(3))
report("closed form with poloidal and toroidal twist at 20 random 2-jets", ok)


# ----------------------------------------------------------------------
print("6. Zonal modes on the sphere (Lemma 3.1)")
# ----------------------------------------------------------------------
def legendre_polys(n):
    P = [[Fr(1)], [Fr(0), Fr(1)]]
    for l in range(1, n):
        a = [Fr(0)] + [Fr(2 * l + 1, l + 1) * c for c in P[l]]
        for i, c in enumerate(P[l - 1]):
            a[i] -= Fr(l, l + 1) * c
        P.append(a)
    return P


def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def padd(a, b, s=1):
    n = max(len(a), len(b))
    r = [(a[i] if i < len(a) else Fr(0)) + s * (b[i] if i < len(b) else Fr(0)) for i in range(n)]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def pder(a):
    return [i * a[i] for i in range(1, len(a))] or [Fr(0)]


P = legendre_polys(25)
ok = True
one = [Fr(1), Fr(0), Fr(-1)]                          # 1 - x^2
for l in range(1, 25):
    k2 = l * (l + 1)
    p, dp = P[l], pder(P[l])
    y = pmul(one, dp)                                 # Y = -(1-x^2) P_l'(x)
    ok &= padd(pder(y), [k2 * c for c in p]) == [0]   # Y_theta = - k^2 sin P_l
    # (1-x^2) y'' + k^2 y = 0  is  Y'' - cot Y' + k^2 Y = 0
    ok &= padd(pmul(one, pder(pder(y))), [k2 * c for c in y]) == [0]
    e = padd(pmul(one, pmul(dp, dp)), [k2 * c for c in pmul(p, p)])      # E/k^2
    ok &= padd(pder(e), [Fr(0)] + [2 * c for c in pmul(dp, dp)], -1) == [0]   # d/dx = 2 x P'^2 : minimum at x=0
    ok &= sum(dp) == Fr(k2, 2) and sum(pder(dp)) == Fr((l - 1) * k2 * (l + 2), 8)
    if l % 2:
        ok &= sum(c * (-1) ** i for i, c in enumerate(dp)) == Fr(k2, 2)  # P_l'(-1) = +k^2/2 for odd l
report("mode equation, monotonicity of the energy, P_l'(+-1), P_l''(1) for l<25 (polynomial identities)", ok)
ok = True
num, den = 1, 1                                       # P_{2n}(0)^2 = (C(2n,n)/4^n)^2
for n in range(0, 1500):
    l = 2 * n + 1
    ok &= 2 * l * l * num * num >= l * den * den
    num, den = num * (2 * n + 1), den * (2 * n + 2)
    if n % 50 == 0:
        g = math.gcd(num, den)
        num, den = num // g, den // g
report("l^2 P_{l-1}(0)^2 >= l/2 for odd l < 3000 (exact)", ok)


# ----------------------------------------------------------------------
print("7. Kerr-Newman: field equations, collars, trapped spheres; exact")
# ----------------------------------------------------------------------
def kn_metric(M, a, Q2, r, x):
    R_ = J3(r, [Fr(1), Fr(0), Fr(0)])
    X_ = J3(x, [Fr(0), Fr(1), Fr(0)])
    Sig = R_ * R_ + a * a * X_ * X_
    Dl = R_ * R_ - 2 * M * R_ + a * a + Q2
    s2 = 1 - X_ * X_
    A = R_ * R_ + a * a
    Si = Sig.inv()
    gtt = -(Dl - a * a * s2) * Si
    gtp = -(a * s2 * (A - Dl)) * Si
    gpp = (A * A - Dl * a * a * s2) * s2 * Si
    z = J3(0)
    return [[gtt, gtp, z, z], [gtp, gpp, z, z], [z, z, Sig * Dl.inv(), z], [z, z, z, Sig * s2.inv()]], Sig.v, Dl.v


ok = True
okf = True
for _ in range(14):
    M, a, Q2 = Fr(rng.randint(1, 9), 4), Fr(rng.randint(1, 9), 5), Fr(rng.randint(0, 9), 7)
    r, x = Fr(rng.randint(-30, 30), 11) + Fr(1, 97), Fr(rng.randint(-9, 9), 10)
    G, Sig, Dl = kn_metric(M, a, Q2, r, x)
    if Dl == 0:
        continue
    g, gi, _, Ric = curvature(G, 2)
    mix = [[sum(gi[i][k] * Ric[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    lam = Q2 / Sig ** 2
    ok &= sum(mix[i][i] for i in range(4)) == 0
    ok &= all(sum(mix[i][k] * mix[k][j] for k in range(4)) == (lam ** 2 if i == j else 0) for i in range(4) for j in range(4))
    s2 = 1 - x * x
    A = r * r + a * a
    # principal frame vector (r^2+a^2) d_t + a d_phi: Ric = lam * g(V,V)... timelike eigenvector of eigenvalue -lam
    V = [A, a, 0, 0]
    ok &= all(sum(mix[i][j] * V[j] for j in range(4)) == -lam * V[i] for i in range(4))
    ok &= sum(g[i][j] * V[i] * V[j] for i in range(4) for j in range(4)) == -Dl * Sig
    ok &= g[0][0] * g[1][1] - g[0][1] ** 2 == -Dl * s2
    # norm of K = d_t + Om d_phi with a Om = 1 - c
    c = rnd(rng)
    Om = (1 - c) / a
    gKK = g[0][0] + 2 * Om * g[0][1] + Om ** 2 * g[1][1]
    okf &= -gKK * Sig == Dl * (x * x + c * s2) ** 2 - s2 * (r * r - c * A) ** 2 / a ** 2
    Om0 = a / A
    okf &= -(g[0][0] + 2 * Om0 * g[0][1] + Om0 ** 2 * g[1][1]) == Dl * Sig / A ** 2
    # d/dr of (r^2+a^2)^2 - Delta a^2 sin^2
    d = 4 * r * A - (2 * r - 2 * M) * a * a * s2
    okf &= d == 4 * r ** 3 + 2 * r * a * a * (2 - s2) + 2 * M * a * a * s2
report("Kerr-Newman: tr Ric = 0, Ric^2 = (Q^2/Sigma^2)^2, time axis of Ric (14 random points)", ok)
report("norms of K on the ring collar and on the sphere collar; area derivative", okf)
# Schwarzschild interior: Kretschmann scalar
ok = True
for r in (Fr(1, 2), Fr(7, 5)):
    M = Fr(1)
    R_ = J3(r, [Fr(1), Fr(0), Fr(0)])
    X_ = J3(Fr(1, 3), [Fr(0), Fr(1), Fr(0)])
    F = 1 - 2 * M * R_.inv()
    s2 = 1 - X_ * X_
    z = J3(0)
    G = [[-F, z, z, z], [z, R_ * R_ * s2, z, z], [z, z, F.inv(), z], [z, z, z, R_ * R_ * s2.inv()]]
    g, gi, Rm = curvature(G, 2, riemann=True)
    N = range(4)
    K = sum(Rm[m][j][k][l] * Rm[m][j][k][l] * g[m][m] * gi[j][j] * gi[k][k] * gi[l][l] for m in N for j in N for k in N for l in N)
    ok &= K == 48 * M ** 2 / r ** 6
report("Schwarzschild interior: Kretschmann scalar = 48 M^2/r^6", ok)
# ring torus |w| = s0, c = gamma s0^2, gamma = (a^2+Q^2)/a^2: leading coefficient a^2 q [(p+q)^2 - q p^2] >= a^2 q^3
ok = True
for q in [Fr(n, 10) for n in range(10, 80, 3)]:
    for p_ in [Fr(n, 20) for n in range(21)]:
        ok &= (p_ + q) ** 2 - q * p_ ** 2 >= q ** 2
report("(p+q)^2 - q p^2 >= q^2 for 0<=p<=1<=q (grid; one-line proof in the paper)", ok)


def ring_norm(M, a, Q2, s0, fac, chi):
    """-g(K,K) Sigma / s0^4 on |w| = fac*s0, exact r(R) by the closed form of int dr/sqrt(Delta)"""
    D = a * a + Q2
    m2 = M * M - D
    u, v = fac * s0 * math.cos(chi), fac * s0 * math.sin(chi)
    if m2 > 0:                                       # r - M = -sqrt(m2) cosh(u0-u)
        q = math.sqrt(m2)
        u0 = math.acosh(M / q)
        r = 2 * q * math.sinh(u0 - u / 2) * math.sinh(u / 2)
    else:                                            # extremal: M - r = M e^{-u}
        r = -M * math.expm1(-u)
    ct, st = -math.sin(v), math.cos(v)
    c = D / (a * a) * s0 * s0
    Dl = r * r - 2 * M * r + D
    return (Dl * (ct * ct + c * st * st) ** 2 - st * st * (r * r - c * (r * r + a * a)) ** 2 / a ** 2) / s0 ** 4


ok = True
low = 9.0
for (M, a, Q2) in ((1, .9, 0), (1, .1, 0), (1, 1., 0), (1, .5, .5), (1, .1, .98), (1, .3, .91), (1, .05, .9)):
    q = (a * a + Q2) / (a * a)
    s0 = 1e-3 * a * a
    m = min(ring_norm(M, a, Q2, s0, fac, 2 * math.pi * i / 200) for i in range(200) for fac in (math.exp(-.02 / q), 1., math.exp(.02 / q)))
    low = min(low, m / (a * a * q ** 3))
    ok &= m > 0.8 * a * a * q ** 3
report("ring collar: K timelike near |w|=s0 for 7 parameter sets incl. extremal (float)", ok, "min(-g(K,K)Sigma/s0^4)/(a^2 q^3) = %.3f" % low)


# Geodesics that stay inside a horizon (proof of Theorem 1(c)).
# Nondegenerate horizon x = 0, coordinates (psi, x, y, theta): the metric is invariant under (x, y) -> (x/c, c y).
# Degenerate horizon rho = 0, coordinates (v, psi, rho, theta): the metric does not depend on v and g_vv = O(rho^2).
rngh = random.Random(77)


def boost_metric(c, y0):
    X, Y, T = J3(0, [Fr(1), Fr(0), Fr(0)]), J3(y0, [Fr(0), Fr(1), Fr(0)]), J3(0, [Fr(0), Fr(0), Fr(1)])
    P = X * Y
    yy, xx, xy, y0_, y3, x0, x3, q00, q03, q33 = [q[0] + q[1] * P + q[2] * T + q[3] * P * T + q[4] * T * T for q in c]
    return [[q00, Y * x0, X * y0_, q03],
            [Y * x0, Y * Y * xx, xy, Y * x3],
            [X * y0_, xy, X * X * yy, X * y3],
            [q03, Y * x3, X * y3, q33]]


def degenerate_metric(c):
    P, T = J3(0, [Fr(1), Fr(0), Fr(0)]), J3(0, [Fr(0), Fr(1), Fr(0)])
    vv, rr, vr, v1, v3, r1, r3, q11, q13, q33 = [q[0] + q[1] * P + q[2] * T + q[3] * P * T + q[4] * T * T for q in c]
    return [[P * P * vv, P * v1, vr, P * v3],
            [P * v1, q11, r1, q13],
            [vr, r1, rr, r3],
            [P * v3, q13, r3, q33]]


ok = True
for trial in range(8):
    c = [[rnd(rngh) for _ in range(5)] for _ in range(10)]
    c[2][0], c[7][0], c[8][0], c[9][0] = [Fr(rngh.randint(*w), 7) for w in ((5, 20), (20, 30), (-5, 5), (20, 30))]
    S = (0, 3)                                                         # psi, theta
    one = curvature(boost_metric(c, Fr(1)), 1)[2]
    for y0 in (Fr(1), Fr(0), Fr(-5, 3)):
        Ga = curvature(boost_metric(c, y0), 1)[2]
        ok &= all(Ga[1][i][j] == 0 for i in (0, 2, 3) for j in (0, 2, 3))   # x = 0 is totally geodesic
        ok &= all(Ga[k][2][j] == 0 for k in S for j in (0, 2, 3))           # psi, theta do not feel y ...
        ok &= all(Ga[k][i][j] == one[k][i][j] for k in S for i in S for j in S)   # ... and move on a fixed sphere
        ok &= Ga[2][2][2] == 0 and all(Ga[2][2][j] == one[2][2][j] for j in S)
        ok &= all(Ga[2][i][j] == y0 * one[2][i][j] for i in S for j in S)   # y'' is linear in (y, y')
    S = (1, 3)
    Ga = curvature(degenerate_metric(c), 2)[2]
    ok &= all(Ga[2][i][j] == 0 for i in (0, 1, 3) for j in (0, 1, 3))
    ok &= Ga[0][0][0] == 0 and all(Ga[k][0][j] == 0 for k in S for j in (0, 1, 3))
report("geodesics inside a horizon: the S^2 part decouples, linear equation along the generators (both types)", ok)


# ----------------------------------------------------------------------
print("8. The bouncing charged shell (Lemma 6.2), M=1, Q^2=27/32; exact in s = sqrt(R)")
# ----------------------------------------------------------------------
Q2 = Fr(27, 32)
ok = okp = oko = True
for i in range(70, 215):
    s = Fr(i, 100)
    R = s * s
    F = 1 - 2 / R + Q2 / R ** 2
    Fp = 2 / R ** 2 - 2 * Q2 / R ** 3
    bi = Fr(9, 4) / s - Fr(27, 32) / s ** 3
    bo = Fr(7, 4) / s - Fr(27, 32) / s ** 3
    V2 = bi * bi - 1
    dbi = (-Fr(9, 4) / s ** 2 + Fr(81, 32) / s ** 4) / (2 * s)          # d beta_in / dR
    acc = bi * dbi                                                       # Rddot = (1/2) d(V^2)/dR
    ok &= bo * bo == F + V2 and bi - bo == 1 / (2 * s)
    kin, kout = acc / bi, (acc + Fp / 2) / bo if bo else None
    if bo == 0:
        continue
    sig8 = 2 * (bi - bo) / R                                             # 8 pi sigma
    p8 = (kout - kin) + (bo - bi) / R                                    # 8 pi p
    okp &= p8 == -sig8 / 4
    oko &= acc == (1 - Fr(1, 2)) * bi * bo / R - Fp * bi / (2 * (bi - bo))
    if s > Fr(3, 4) and s < Fr(204904, 100000):
        ok &= V2 > 0 and bo > 0
report("beta_in, beta_out, Rdot^2 > 0 between the turning points, beta_out > 0", ok)
report("surface stress p = -sigma/4 and the shell equation (6.4) with kappa = -1/4", okp and oko)
ok = all(32 * x ** 3 - 72 * x ** 2 + 27 == (4 * x - 3) * (8 * x * x - 12 * x - 9) for x in map(Fr, range(6)))
s = Fr(3, 4)
R = s * s
ok &= Fr(9, 4) / s - Fr(27, 32) / s ** 3 == 1 and Fr(7, 4) / s - Fr(27, 32) / s ** 3 == Fr(1, 3)
ok &= 1 - 2 / R + Q2 / R ** 2 == Fr(1, 9)
ok &= R < 1 and (1 - R) ** 2 > 1 - Q2                                    # R_b < r_-
report("bounce at R = 9/16 < r_-, F = 1/9, beta_out = 1/3; turning-point cubic", ok)
s0 = (3 + 3 * math.sqrt(3)) / 4
R0 = s0 ** 2
F0 = 1 - 2 / R0 + 27 / 32 / R0 ** 2
Fp0 = 2 / R0 ** 2 - 27 / 16 / R0 ** 3
keq = 0.5 * (R0 * Fp0 / (2 * math.sqrt(F0) * (1 - math.sqrt(F0))) - 1)
acc0 = 0.5 * math.sqrt(F0) / R0 - Fp0 / (2 * (1 - math.sqrt(F0)))
report("rest at R0 = (9/8)(2+sqrt 3): equilibrium kappa in (-1/2,1), collapse for kappa=-1/4",
       -0.5 < keq < 1 and acc0 < 0 and R0 > 1 + math.sqrt(5 / 32),
       "R0 = %.5f, kappa_eq = %.5f, Rddot(-1/4) = %.4f, r- = %.5f, r+ = %.5f" % (R0, keq, acc0, 1 - math.sqrt(5 / 32), 1 + math.sqrt(5 / 32)))


# a full ramped trajectory (float RK4): static -> ramp -> collapse -> bounce
def F_(R):
    return 1 - 2 / R + 27 / 32 / R ** 2


def rhs(R, V, kap):
    bi, bo = math.sqrt(1 + V * V), math.sqrt(F_(R) + V * V)
    Fp = 2 / R ** 2 - 27 / 16 / R ** 3
    return (1 + 2 * kap) * bi * bo / R - Fp * bi / (2 * (bi - bo))


def smooth(t):
    if t <= 0:
        return 0.
    if t >= 1:
        return 1.
    a, b = math.exp(-1 / t), math.exp(-1 / (1 - t))
    return a / (a + b)


nu, dt, R_, V_, tau = 0.05, 5e-4, R0, 0., 0.
kapf = lambda t: keq + (-0.25 - keq) * smooth(t / nu)
minbo = 9.
kmin, kmax = 9., -9.
while True:
    k1 = (V_, rhs(R_, V_, kapf(tau)))
    k2 = (V_ + dt / 2 * k1[1], rhs(R_ + dt / 2 * k1[0], V_ + dt / 2 * k1[1], kapf(tau + dt / 2)))
    k3 = (V_ + dt / 2 * k2[1], rhs(R_ + dt / 2 * k2[0], V_ + dt / 2 * k2[1], kapf(tau + dt / 2)))
    k4 = (V_ + dt * k3[1], rhs(R_ + dt * k3[0], V_ + dt * k3[1], kapf(tau + dt)))
    Rn = R_ + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
    Vn = V_ + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    tau += dt
    minbo = min(minbo, math.sqrt(F_(Rn) + Vn * Vn) if F_(Rn) + Vn * Vn > 0 else -1)
    if (V_ < 0 <= Vn) or tau > 60:
        break
    R_, V_ = Rn, Vn
report("ramped trajectory (float): static star collapses and bounces inside r_- with beta_out > 0",
       tau < 60 and abs(R_ - 9 / 16) < 0.02 and minbo > 0,
       "bounce at R = %.4f after proper time %.3f, min beta_out = %.4f" % (R_, tau, minbo))


# ----------------------------------------------------------------------
print("9. Dust profile and the Schwarzschild wedge (Theorem 4)")
# ----------------------------------------------------------------------
ok = True
for A in (10., 100., 1e4):
    eps = 1 / A
    n = 4000
    ph = dph = 0.
    prev = 0.
    for i in range(1, n + 1):
        X = eps * i / n
        cur = A * math.exp(1 - eps / X)
        ph += dph * eps / n + 0.25 * (prev + cur) * (eps / n) ** 2
        dph += 0.5 * (prev + cur) * eps / n
        ok &= dph <= X * cur * (1 + 1e-9) and ph <= 0.5 * X * X * cur * (1 + 1e-9)
        prev = cur
    ok &= dph <= 1 and abs(cur - A) < 1e-6 * A and A * math.exp(1 - 2) >= A / math.e * (1 - 1e-12)
report("phi' <= X phi'', phi <= X^2 phi''/2, phi'(eps) <= 1, phi''(eps)=A (float quadrature)", ok)
ok = True
for r2 in (0.3, 1.0, 1.7, 1.99):
    n = 20000
    S = sum((r2 * (i + .5) / n) / (2 - r2 * (i + .5) / n) for i in range(n)) * r2 / n
    ok &= abs(S - (-r2 - 2 * math.log(1 - r2 / 2))) < 1e-4
report("int_0^r2 r dr/(2M-r) = -r2 - 2M log(1 - r2/2M) (M=1)", ok)
ok = True
for r in (Fr(1, 10), Fr(1), Fr(19, 10)):
    for lam in (Fr(1, 100), Fr(1), Fr(7)):
        F = 2 / r - 1                                 # g = -dr^2/F + F dt^2 + ..., conormal dt - (1+lam) dr/F
        nn = 1 / F - F * ((1 + lam) / F) ** 2
        ok &= nn == (1 - (1 + lam) ** 2) / F and nn < 0
report("the lateral boundary of the wedge has timelike conormal (exact, M=1)", ok)
# -F dt^2 + dr^2/F + r^2 dOmega^2 with F = 1 - 2m(r)/r and m' = r^2 phi: density phi/4pi, radial pressure -phi/4pi,
# tangential pressures -phi/4pi - r phi'/8pi.  Exact brute-force Ricci tensor at random jets, F of both signs.
ok = True
signs = set()
for _ in range(24):
    r, x, m = Fr(rng.randint(3, 40), 11), Fr(rng.randint(-9, 9), 10), Fr(rng.randint(1, 60), 13)
    p0, p1 = Fr(rng.randint(0, 30), 7), Fr(rng.randint(-30, 0), 7)
    if r == 2 * m:
        continue
    r_ = J3(r, [Fr(1), Fr(0), Fr(0)])
    x_ = J3(x, [Fr(0), Fr(1), Fr(0)])
    hm = [[Fr(0)] * 3 for _ in range(3)]
    hm[0][0] = 2 * r * p0 + r * r * p1
    m_ = J3(m, [r * r * p0, Fr(0), Fr(0)], hm)
    F_j = 1 - 2 * m_ * r_.inv()
    signs.add(F_j.v > 0)
    z = J3(0)
    G = [[-F_j, z, z, z], [z, r_ * r_ * (1 - x_ * x_), z, z], [z, z, F_j.inv(), z], [z, z, z, r_ * r_ * (1 - x_ * x_).inv()]]
    g, gi, _, Ric = curvature(G, 2)
    sc = sum(gi[i][j] * Ric[i][j] for i in range(4) for j in range(4))
    ein = [[sum(gi[i][k] * Ric[k][j] for k in range(4)) - (sc / 2 if i == j else 0) for j in range(4)] for i in range(4)]
    want = [-2 * p0, -2 * p0 - r * p1, -2 * p0, -2 * p0 - r * p1]      # 8 pi T^i_j in the order t, angle, r, polar
    ok &= all(ein[i][j] == (want[i] if i == j else 0) for i in range(4) for j in range(4))
report("weak-energy Schwarzschild filling: 8 pi T = diag(-2phi, -2phi - r phi', -2phi, -2phi - r phi') (exact)", ok and signs == {True, False})


# ----------------------------------------------------------------------
print("10. Two explicit healed interiors, sampled; energy conditions certified exactly for the sampled matrices")
# ----------------------------------------------------------------------
def step(t):
    """smooth step with derivatives"""
    if t <= 0.:
        return 0., 0., 0.
    if t >= 1.:
        return 1., 0., 0.
    g = 1. / t - 1. / (1 - t)
    if g > 700:
        return 0., 0., 0.
    if g < -700:
        return 1., 0., 0.
    g1 = -1. / t ** 2 - 1. / (1 - t) ** 2
    g2 = 2. / t ** 3 - 2. / (1 - t) ** 3
    S = 1. / (1. + math.exp(g))
    Sp = -S * (1 - S) * g1
    return S, Sp, -Sp * (1 - 2 * S) * g1 - S * (1 - S) * g2


def stepJ(j):
    return j.fn(*step(j.c[0]))


def frame(fields):
    uu, ux, xx = ricci_axi(*fields)
    f, E, b, al, T = fields
    n = [math.sqrt(E.c[0]), math.sqrt(E.c[0]), b.c[0]]
    R = [[0.] * 4 for _ in range(4)]
    R[0][0] = uu
    for i in range(3):
        R[0][i + 1] = R[i + 1][0] = ux[i] / n[i]
        for j in range(3):
            R[i + 1][j + 1] = xx[i][j] / n[i] / n[j]
    return R


def margin(R):
    """largest c (relative to the largest entry of R) with R - c Id in C, by bisection"""
    top = max(abs(x) for r in R for x in r)
    S = [[x / top for x in r] for r in R]
    lo, hi = 0., 1.
    if certificate(S, True) is None:
        return -1.
    for _ in range(9):
        m = (lo + hi) / 2
        if certificate([[S[i][j] - (m if i == j else 0.) for j in range(4)] for i in range(4)], True) is None:
            hi = m
        else:
            lo = m
    return lo


def exact_ok(R):
    top = max(abs(x) for r in R for x in r)
    S = [[Fr(x / top) for x in r] for r in R]
    for i in range(4):
        for j in range(i):
            S[i][j] = S[j][i]
    c = certificate([[float(x) for x in r] for r in S], True, middle=True)
    return c is not None and sec_with(S, Fr(c[0]), True) and dec_with(S, Fr(c[1]), True)


# (a) Kerr ring, M=1, a=0.9
class Ring:
    M, a, c, s0 = 1.0, 0.9, 1e-4, 1.2e-3
    X2, k, X1, dc, dS, lam = 0.5, 200, 0.22, 0.08, 0.25, 200.

    def __init__(s):
        s.sq = math.sqrt(s.M ** 2 - s.a ** 2)
        s.u0 = math.acosh(s.M / s.sq)
        f0, E, b, w0 = s.kerr(0.5, 1.0)
        s.fc, s.bc, s.ec, s.wc = 1.3 * f0.c[0], b.c[0], E.c[0] * math.exp(1.0), w0.c[0]
        s.Lam = s.lam * s.bc / s.fc

    def kerr(s, X, y):
        jX, jy = J2((X, 1., 0., 0., 0., 0.)), J2((y, 0., 1., 0., 0., 0.))
        rad = (jX * -1.0).exp() * s.s0
        R, T = rad * jy.cos(), rad * jy.sin()
        r = ((R * -1.0) + s.u0).cosh() * (-s.sq) + s.M
        sD = ((R * -1.0) + s.u0).sinh() * s.sq
        ct, st = T.sin() * -1.0, T.cos()
        Sig = r * r + ct * ct * (s.a ** 2)
        Om = (1 - s.c) / s.a
        st2 = st * st
        A = 1.0 - st2 * (s.a * Om)
        B = (r * r + s.a ** 2) * Om - s.a
        f02 = (sD * sD * A * A - st2 * B * B) * Sig.inv()
        f0 = f02.sqrt()
        gKp = (sD * sD * A * s.a * st2 + st2 * B * (r * r + s.a ** 2)) * Sig.inv()
        return f0, Sig * rad * rad, sD * st * f0.inv(), gKp * f02.inv() * -1.0

    def fields(s, X, y):
        jX, jy = J2((X, 1., 0., 0., 0., 0.)), J2((y, 0., 1., 0., 0., 0.))
        T = J2.const(0.)
        rad2 = (jX * -2.0).exp()
        if X < s.X2 + s.dS:
            f0, E, b, w0 = s.kerr(X, y)
            ph = (jX.inv() * -1.6).exp() * 6.0 if X > 0 else J2.const(0.)
            f, E, b, al = f0 * (ph + 1.0), E * (1.0 - ph) * (1.0 - ph), b * (1.0 - ph), w0
            if X > s.X2:
                S = stepJ((jX - s.X2) * (1 / s.dS))
                f = ((f * (1 / s.fc)).log() * (1.0 - S)).exp() * s.fc
                b = ((b * (1 / s.bc)).log() * (1.0 - S)).exp() * s.bc
                E = ((E * rad2.inv() * (1 / s.ec)).log() * (1.0 - S)).exp() * s.ec * rad2
                al = al * (1.0 - S) + S * s.wc
        else:
            f, E, b, al = J2.const(s.fc), rad2 * s.ec, J2.const(s.bc), J2.const(s.wc)
        if s.X1 < X < s.X2 + 3 / s.k:
            out = 1.0 - stepJ((jX - (s.X2 + 1.0 / s.k)) * float(s.k))
            al = al + stepJ((jX - s.X1) * (1 / s.dc)) * ((jX - s.X2) * float(s.k)).exp() * out * (jy * float(s.k)).cos() * s.Lam
        if X > s.X2:                                  # swirl (tau/2) kappa rho^2 dy, T = d_X of it
            kap = stepJ((jX - s.X2) * float(s.k))
            sw = kap * ((jX - s.X2) * -2.0).exp() * (100. * s.Lam)
            T = J2((sw.c[1], sw.c[3], sw.c[4], 0., 0., 0.))
        return f, E, b, al, T


# (b) Reissner-Nordstrom, M=1, Q^2=27/32, ball core for r < r0 = 1/2
def legendre_pair(l, x):
    p0, p1 = 1.0, x
    for n in range(1, l):
        p0, p1 = p1, ((2 * n + 1) * x * p1 - n * p0) / (n + 1)
    return p1, l * (p0 - x * p1) / (1 - x * x)


class Ball:
    r0, l, X1, dc, X2, X3, lam = 0.5, 3001, 0.018, 0.006, 0.040, 0.140, 1e6

    def __init__(s):
        s.m = math.sqrt(5 / 32)
        s.u0 = math.acosh((1 - s.r0) / s.m)
        s.k = math.sqrt(s.l * (s.l + 1))
        f0, r = s.rn(J2((s.X2, 1., 0., 0., 0., 0.)))
        s.fc, s.ec = f0.c[0], r.c[0]
        s.Lam = s.lam * s.ec / s.fc / s.k

    def rn(s, jX):
        r = (jX + s.u0).cosh() * (-s.m) + 1.0
        ri = r.inv()
        return (1.0 - 2.0 * ri + (27 / 32) * ri * ri).sqrt(), r

    def fields(s, X, th, leg):
        jX, jt = J2((X, 1., 0., 0., 0., 0.)), J2((th, 0., 1., 0., 0., 0.))
        st = jt.sin()
        rho = ((jX - s.X2) * -1.0).exp()
        if X < s.X3:
            f0, r = s.rn(jX)
            ph = (jX.inv() * -0.1).exp() * 0.35 if X > 0 else J2.const(0.)
            f, rr = f0 * (ph + 1.0), r * (1.0 - ph)
            if X > s.X2:
                S = stepJ((jX - s.X2) * (1 / (s.X3 - s.X2)))
                f = ((f * (1 / s.fc)).log() * (1.0 - S)).exp() * s.fc
                rr = ((rr * rho.inv() * (1 / s.ec)).log() * (1.0 - S)).exp() * s.ec * rho
        else:
            f, rr = J2.const(s.fc), rho * s.ec
        al = T = J2.const(0.)
        k = s.k
        if X > s.X1:
            P_, dP = leg
            si, co = math.sin(th), math.cos(th)
            Y = J2((-si * si * dP, 0., -k * k * si * P_, 0., 0., -k * k * (co * P_ - si * si * dP)))
            cut = stepJ((jX - s.X1) * (1 / s.dc))
            z = 1.0 if X <= s.X2 else 1.0 - stepJ((jX - s.X2) * k - 1.0)
            if (X - s.X2) * k < 2.5:
                al = cut * ((jX - s.X2) * k).exp() * z * Y
            if X > s.X2:                              # core: -(1-z) k varpi^2 dphi + kappa k varpi^2 dz
                kap = stepJ((jX - s.X2) * k)
                al = al - (1.0 - z) * rho * rho * st * st * k
                dk = J2((kap.c[1], kap.c[3], 0., 0., 0., 0.))
                T = (kap * 2.0 * rho * rho * rho * st - dk * rho * rho * rho * st * st * st) * (k * s.Lam)
            al = al * s.Lam
        return f, rr * rr, rr * st, al, T


ring = Ring()
worst = 0.
for X in (0.0, 0.3, 0.6):
    for i in range(8):
        f0, E, b, w0 = ring.kerr(X, 0.1 + i)
        R = frame((f0, E, b, w0, J2.const(0.)))
        Rs = frame((f0, E, b, J2.const(0.), J2.const(0.)))      # size of the separate terms
        worst = max(worst, max(abs(x) for r in R for x in r) / max(abs(x) for r in Rs for x in r))
report("Kerr collar evaluated in floats is vacuum up to round-off", worst < 1e-5, "relative residual %.1e" % worst)

zones = {}


def scan(label, pts):
    lo, good, n = 9., True, 0
    for fields in pts:
        R = frame(fields)
        lo = min(lo, margin(R))
        good &= exact_ok(R)
        n += 1
    report("%-42s DEC and SEC strict at all %4d points" % (label, n), good, "relative margin >= %.3f" % lo)


def ring_pts(Xs, na=5, nb=6):
    for X in Xs:
        for i in range(na):
            for j in range(nb):
                yield ring.fields(X, 2 * math.pi * (i / na + j / nb / ring.k) + 0.01)


print("  (a) Kerr M=1, a=0.9: solid torus replacing the ring, |w| < s0 = 0.0012")
scan("dust layer        X in [0.06,0.22]", ring_pts([0.06, 0.08, 0.1, 0.13, 0.16, 0.19, 0.22]))
scan("twist switched on X in [0.23,0.50]", ring_pts([0.23, 0.25, 0.27, 0.29, 0.31, 0.35, 0.4, 0.43, 0.45, 0.47, 0.49, 0.5]))
scan("transition        X in [0.50,0.515]", ring_pts([0.5 + x / 200 for x in (0.1, 0.3, 0.5, 0.8, 1., 1.2, 1.5, 1.8, 2., 2.5)]))
scan("core              X in [0.52,6]", ring_pts([0.52, 0.55, 0.6, 0.65, 0.7, 0.74, 0.8, 1., 2., 6.]))
f, E, b, al, T = ring.fields(0.5, 0.0)
report("Kerr ring: the orbit of d_phi at X=0.5, y=0 is a closed timelike curve", f.c[0] * abs(al.c[0]) > b.c[0],
       "g(d_phi,d_phi)/b^2 = %.3g" % (1 - (f.c[0] * al.c[0] / b.c[0]) ** 2))

ball = Ball()
ths = [t + d / ball.k for t in (1e-3, 3e-3, 0.01, 0.1, 0.5, 1.0, math.pi / 2, 2.0, 2.9, math.pi - 2e-3) for d in (0., 0.8, 1.6, 2.4)]
legs = [legendre_pair(ball.l, math.cos(t)) for t in ths]


def ball_pts(Xs):
    for X in Xs:
        for t, lg in zip(ths, legs):
            yield ball.fields(X, t, lg)


print("  (b) Reissner-Nordstrom M=1, Q^2=27/32: ball replacing r < 1/2, mode l=3001")
scan("dust layer        X in [0.006,0.018]", ball_pts([0.006, 0.008, 0.01, 0.013, 0.016, 0.018]))
scan("twist switched on X in [0.018,0.040]", ball_pts([0.0185, 0.02, 0.021, 0.022, 0.024, 0.027, 0.03, 0.032, 0.034, 0.036, 0.038, 0.04]))
scan("transition        X in [0.040,0.0408]", ball_pts([ball.X2 + q / ball.k for q in (.2, .5, .8, .95, 1.1, 1.4, 1.6, 1.8, 1.9, 2.1)]))
scan("core              X in [0.041,3]", ball_pts([0.041, 0.05, 0.07, 0.1, 0.13, 0.139, 0.15, 0.3, 1.0, 3.0]))
f, E, b, al, T = ball.fields(0.3, math.pi / 2, legendre_pair(ball.l, 0.0))
report("RN ball: the orbit of d_phi at X=0.3 on the equator is a closed timelike curve", f.c[0] * abs(al.c[0]) > b.c[0],
       "g(d_phi,d_phi)/b^2 = %.3g" % (1 - (f.c[0] * al.c[0] / b.c[0]) ** 2))

# ----------------------------------------------------------------------
print("11. First focal point of an equatorial null normal in example (b)  (Section 7, consistency with Kriele's theorem)")
# ----------------------------------------------------------------------
# Null geodesics with energy 1 and zero angular momentum project to geodesics of Psi^2 (dX^2+dtheta^2),
# Psi^2 = E (1/f^2 - alpha^2/b^2).  A nearby member of the family, theta = pi/2 + eta(X), obeys
# (Psi eta')' = Psi_{theta theta} eta, eta(0) = 1, eta'(0) = 0.
leg0 = legendre_pair(ball.l, 0.0)


def quotient(X):
    f, E, b, al, T = ball.fields(X, math.pi / 2, leg0)
    return f.c[0] * abs(al.c[0]) / b.c[0]


def psi2(X):
    f, E, b, al, T = ball.fields(X, math.pi / 2, leg0)
    return (E * ((f * f).inv() - al * al * (b * b).inv())).c


lo, hi = ball.X1, ball.X2
ok = quotient(hi) > 1 and quotient(lo + 1e-4) < 1
for _ in range(60):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if quotient(mid) < 1 else (lo, mid)
Xb = lo
steps, X, eta, mom_, least = 20000, 0., 1., 0., 1.
h = Xb * (1 - 1e-9) / steps
for i in range(steps):
    c = psi2(X + h / 2)
    ok &= c[0] > 0 and abs(c[2]) <= 1e-6 * c[0] and c[5] >= -1e-9 * c[0]
    P_ = math.sqrt(c[0])
    old = mom_
    mom_ += h * c[5] / (2 * P_) * eta
    eta += h * (old + mom_) / 2 / P_
    least = min(least, eta)
    X += h
report("no focal point before d_phi becomes null; this happens inside the dust layer", ok and least >= 1 and Xb < ball.X2,
       "X_b = %.4f < %.3f, eta grows from 1 to %.2f" % (Xb, ball.X2, eta))

print("-" * 78)
print("%d checks, %d failed, %.1f s" % (len(RESULTS), RESULTS.count(False), time.time() - t0))
sys.exit(0 if all(RESULTS) else 1)
