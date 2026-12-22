#!/usr/bin/env python3
"""Exact checks for the paper "Isolated stationary spacetimes satisfying the null energy condition are globally
hyperbolic or totally vicious" (eternal-time-machines.tex / .pdf).  Statements are referred to by name.

Usage: python3 verify_time_machines.py        (standard library only, one CPU core, about one second)

Everything in parts A-H is exact rational arithmetic (fractions.Fraction) or exact polynomial algebra.

  A. Lemma 1: Ricci and Einstein tensor of g = -N^2 (dt+w)^2 + h for arbitrary N, w, h.  The curvature is computed
     by brute force from the 2-jet of the 4x4 metric and compared with the closed formulas at random rational 2-jets.
  B. Lemma 4: the equation for the light-cone slope of a circular metric, same method, and its angular form.
  C. Theorem 3(a), the time machine on R^4: B and curl B as identities in Q[x,y,z,(1+r^2)^(-1/2)], the two
     polynomial inequalities (Sturm sequences), the metric itself by brute force at rational points, the closed
     timelike curves, and the numbers quoted in the remarks.
  D. Theorem 3(b), the traversable wormhole: the same.
  E. Theorem 4: the zero-momentum dipole on Schwarzschild; the linearised Newtonian dust layer.
  F. The algebra of the energy conditions (Lemma 2).
  G. Section 8.1: the matter of metric (a) as a Maxwell field plus a remainder (the strings test is not used in the paper).
  H. Controls: wrong signs, too small a twist, and the circular version of metric (a) must be rejected.
  I. A floating-point illustration of Theorem 4 (dust layer with an exact Kerr exterior); not used in any proof.

NOT checked by this script: the analysis (maximum principle, null splitting theorem, positive mass theorem, contact
forms, the limit "layer radius to infinity").  Those steps are proved or cited in the paper.
"""
import math
import random
import sys
import time
from fractions import Fraction as Fr

T0 = time.time()
RESULTS = []
RNG = random.Random(20261221)


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name)
    sys.stdout.flush()


# ----------------------------------------------------------------------------------------------------------
# 2-jets in n variables over any field-like ring (Fraction, float, Dual)
# ----------------------------------------------------------------------------------------------------------
class Jet:
    __slots__ = ("n", "v", "d", "h")

    def __init__(self, n, v, d=None, h=None):
        self.n = n
        self.v = v
        z = v * 0
        self.d = d if d is not None else [z] * n
        self.h = h if h is not None else [[z] * n for _ in range(n)]

    def _lift(self, o):
        return o if isinstance(o, Jet) else Jet(self.n, self.v * 0 + o)

    def __add__(self, o):
        o = self._lift(o)
        r = range(self.n)
        return Jet(self.n, self.v + o.v, [self.d[i] + o.d[i] for i in r],
                   [[self.h[i][j] + o.h[i][j] for j in r] for i in r])

    __radd__ = __add__

    def __neg__(self):
        return Jet(self.n, -self.v, [-a for a in self.d], [[-a for a in row] for row in self.h])

    def __sub__(self, o):
        return self + (-self._lift(o))

    def __rsub__(self, o):
        return self._lift(o) + (-self)

    def __mul__(self, o):
        if not isinstance(o, Jet):
            return Jet(self.n, self.v * o, [a * o for a in self.d], [[a * o for a in row] for row in self.h])
        r = range(self.n)
        a, b = self, o
        h = [[None] * self.n for _ in r]
        for i in r:
            for j in range(i, self.n):
                h[i][j] = h[j][i] = a.h[i][j] * b.v + a.d[i] * b.d[j] + a.d[j] * b.d[i] + a.v * b.h[i][j]
        return Jet(self.n, a.v * b.v, [a.d[i] * b.v + a.v * b.d[i] for i in r], h)

    __rmul__ = __mul__

    def f(self, f0, f1, f2):
        """Composition with a function of one variable whose value and two derivatives at self.v are given."""
        r = range(self.n)
        return Jet(self.n, f0, [f1 * self.d[i] for i in r],
                   [[f1 * self.h[i][j] + f2 * self.d[i] * self.d[j] for j in r] for i in r])

    def inv(self):
        u = 1 / self.v
        return self.f(u, -u * u, 2 * u * u * u)

    def __truediv__(self, o):
        if not isinstance(o, Jet):                                                                 # stays exact for int o
            return Jet(self.n, self.v / o, [a / o for a in self.d], [[a / o for a in row] for row in self.h])
        return self * o.inv()

    def __rtruediv__(self, o):
        return self._lift(o) * self.inv()


def var(n, i, v):
    one, z = v * 0 + 1, v * 0
    return Jet(n, v, [one if j == i else z for j in range(n)])


def matinv(A):
    """Inverse by Gauss-Jordan elimination (exact over Fraction)."""
    n = len(A)
    z = A[0][0] * 0
    M = [list(A[i]) + [z + 1 if i == j else z for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M[i][c]))
        M[c], M[p] = M[p], M[c]
        q = 1 / M[c][c]
        M[c] = [a * q for a in M[c]]
        for i in range(n):
            if i != c:
                m = M[i][c]
                M[i] = [a - m * b for a, b in zip(M[i], M[c])]
    return [row[n:] for row in M]


def curvature(g):
    """g: n x n matrix of Jets in n variables.  Returns (metric, inverse, Christoffel symbols of first kind, Ricci).
    Sign convention: the Ricci tensor of a round sphere is positive."""
    n = len(g)
    r = range(n)
    g0 = [[g[a][b].v for b in r] for a in r]
    gi = matinv(g0)
    G1 = [[[(g[e][b].d[c] + g[e][c].d[b] - g[b][c].d[e]) / 2 for c in r] for b in r] for e in r]
    Gu = [[[sum(gi[e][f] * G1[f][b][c] for f in r) for c in r] for b in r] for e in r]
    Ric = [[None] * n for _ in r]
    for b in r:
        for d in range(b, n):
            s = g0[0][0] * 0
            for a in r:
                for c in r:
                    if gi[a][c] == 0:
                        continue
                    R = (g[a][d].h[b][c] + g[b][c].h[a][d] - g[a][c].h[b][d] - g[b][d].h[a][c]) / 2
                    for e in r:
                        R += Gu[e][b][c] * G1[e][a][d] - Gu[e][b][d] * G1[e][a][c]
                    s += gi[a][c] * R
            Ric[b][d] = Ric[d][b] = s
    return g0, gi, Gu, Ric


def einstein(g):
    g0, gi, _, Ric = curvature(g)
    r = range(len(g))
    S = sum(gi[a][b] * Ric[a][b] for a in r for b in r)
    return g0, gi, Ric, [[Ric[a][b] - g0[a][b] * S / 2 for b in r] for a in r]


def bil(T, u, v):
    return sum(T[a][b] * u[a] * v[b] for a in range(len(u)) for b in range(len(v)))


def rq(k=6, d=5):
    return Fr(RNG.randint(-k, k), RNG.randint(1, d))


def rjet(n, dep, v=None):
    """Random rational 2-jet in n variables depending only on the variables in dep."""
    J = Jet(n, Fr(v) if v is not None else rq())
    J.d = [rq() if i in dep else Fr(0) for i in range(n)]
    h = [[Fr(0)] * n for _ in range(n)]
    for i in dep:
        for j in dep:
            if i <= j:
                h[i][j] = h[j][i] = rq()
    J.h = h
    return J


def stationary(N2, w, h):
    """-N^2 (dt+w)^2 + h as a 4x4 matrix of jets; N2 = N^2 as a jet."""
    g = [[None] * 4 for _ in range(4)]
    g[0][0] = -N2
    for i in range(3):
        g[0][i + 1] = g[i + 1][0] = -(N2 * w[i])
        for j in range(3):
            g[i + 1][j + 1] = h[i][j] - N2 * w[i] * w[j]
    return g


def sub3(J):
    """The same jet as a function of the three spatial variables."""
    return Jet(3, J.v, J.d[1:], [row[1:] for row in J.h[1:]])


# ----------------------------------------------------------------------------------------------------------
# polynomials over Q in named variables, and Sturm sequences
# ----------------------------------------------------------------------------------------------------------
class P:
    """Polynomial {exponent tuple: Fraction}."""
    __slots__ = ("c",)
    nv = 0

    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v != 0}

    @staticmethod
    def of(x):
        return x if isinstance(x, P) else P({(0,) * P.nv: Fr(x)})

    def __add__(self, o):
        o = P.of(o)
        c = dict(self.c)
        for k, v in o.c.items():
            c[k] = c.get(k, 0) + v
        return P(c)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-P.of(o))

    def __rsub__(self, o):
        return P.of(o) - self

    def __mul__(self, o):
        o = P.of(o)
        c = {}
        for k, v in self.c.items():
            for l, w in o.c.items():
                m = tuple(a + b for a, b in zip(k, l))
                c[m] = c.get(m, 0) + v * w
        return P(c)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = P.of(1)
        for _ in range(n):
            r = r * self
        return r

    def diff(self, i):
        c = {}
        for k, v in self.c.items():
            if k[i]:
                m = list(k)
                m[i] -= 1
                c[tuple(m)] = v * k[i]
        return P(c)


def gens(n):
    P.nv = n
    return [P({tuple(1 if j == i else 0 for j in range(n)): Fr(1)}) for i in range(n)]


def coeffs(p, i=0):
    """Coefficient list (constant term first) of a polynomial in one variable."""
    out = [Fr(0)] * (max([k[i] for k in p.c], default=0) + 1)
    for k, v in p.c.items():
        out[k[i]] += v
    return out


def ev(c, x):
    r = Fr(0)
    for a in reversed(c):
        r = r * x + a
    return r


def sturm_roots(c, a, b):
    """Number of distinct real roots of the polynomial with coefficient list c in (a, b]; c(a), c(b) nonzero."""
    def trim(p):
        while len(p) > 1 and p[-1] == 0:
            p = p[:-1]
        return p

    def rem(p, q):
        p = list(p)
        while len(p) >= len(q) and any(p):
            f = p[-1] / q[-1]
            s = len(p) - len(q)
            for i, x in enumerate(q):
                p[i + s] -= f * x
            p.pop()
        return trim(p or [Fr(0)])
    seq = [trim(list(c)), trim([i * x for i, x in enumerate(c)][1:] or [Fr(0)])]
    while any(seq[-1]):
        r = rem(seq[-2], seq[-1])
        if not any(r):
            break
        seq.append([-x for x in r])

    def changes(x):
        s = [v for v in (ev(p, x) for p in seq) if v != 0]
        return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))
    return changes(a) - changes(b)


def positive_on(c, a, b=None):
    """Exact proof that the polynomial is > 0 on [a, b] (b=None: on [a, infinity))."""
    if b is None:
        if c[-1] <= 0:
            return False
        b = max(a + 1, 2 + max(abs(x / c[-1]) for x in c))          # beyond Cauchy's bound for the roots
    return ev(c, a) > 0 and ev(c, b) > 0 and sturm_roots(c, Fr(a), Fr(b)) == 0


# ----------------------------------------------------------------------------------------------------------
print("A. Lemma 1: curvature of -N^2 (dt+w)^2 + h")
# ----------------------------------------------------------------------------------------------------------
def lemma1_rhs(N, w, h, sign=1):
    """Closed formulas (2)-(4) at a point; N, w, h jets in 3 variables.  Returns R00, R0i, Rij (frame e0, ei)."""
    r = range(3)
    h0, hi, Gu, RicH = curvature(h)
    F = [[w[j].d[i] - w[i].d[j] for j in r] for i in r]
    dF = [[[w[j].h[i][k] - w[i].h[j][k] for k in r] for j in r] for i in r]                      # d_k F_ij
    HN = [[N.h[i][j] - sum(Gu[k][i][j] * N.d[k] for k in r) for j in r] for i in r]
    lap = sum(hi[i][j] * HN[i][j] for i in r for j in r)
    FF = [[sum(hi[k][l] * F[i][k] * F[j][l] for k in r for l in r) for j in r] for i in r]       # F_ik F_j^k
    F2 = sum(hi[i][j] * FF[i][j] for i in r for j in r)
    n = N.v
    # nabla_k (N^3 F_ij) = 3 N^2 N_k F_ij + N^3 (d_k F_ij - G^l_ki F_lj - G^l_kj F_il)
    div = []
    for i in r:
        s = Fr(0)
        for j in r:
            for k in r:
                cov = dF[i][j][k] - sum(Gu[l][k][i] * F[l][j] + Gu[l][k][j] * F[i][l] for l in r)
                s += hi[j][k] * (3 * n * n * N.d[k] * F[i][j] + n ** 3 * cov)
        div.append(s)
    R00 = lap / n + n * n * F2 / 4
    R0i = [-sign * div[i] / (2 * n * n) for i in r]
    Rij = [[RicH[i][j] - HN[i][j] / n + n * n * FF[i][j] / 2 for j in r] for i in r]
    return R00, R0i, Rij


def lemma1_test(sign=1):
    while True:
        N4 = rjet(4, (1, 2, 3), RNG.randint(1, 5))
        w4 = [rjet(4, (1, 2, 3)) for _ in range(3)]
        A = [[rq(3, 2) for _ in range(3)] for _ in range(3)]
        h4 = [[None] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(i, 3):
                v = sum(A[k][i] * A[k][j] for k in range(3)) + (1 if i == j else 0)               # positive definite
                h4[i][j] = h4[j][i] = rjet(4, (1, 2, 3), v)
        break
    _, _, Ric, _ = einstein(stationary(N4 * N4, w4, h4))
    n = N4.v
    e = [[1 / n, Fr(0), Fr(0), Fr(0)]] + [[-w4[i].v] + [Fr(int(j == i)) for j in range(3)] for i in range(3)]
    R00, R0i, Rij = lemma1_rhs(sub3(N4), [sub3(x) for x in w4], [[sub3(x) for x in row] for row in h4], sign)
    ok = bil(Ric, e[0], e[0]) == R00
    ok &= all(bil(Ric, e[0], e[i + 1]) == R0i[i] for i in range(3))
    ok &= all(bil(Ric, e[i + 1], e[j + 1]) == Rij[i][j] for i in range(3) for j in range(3))
    return ok


check("formulas for R(e0,e0), R(e0,ei), R(ei,ej) at 12 random rational 2-jets of (N, w, h)",
      all(lemma1_test() for _ in range(12)))


# ----------------------------------------------------------------------------------------------------------
print("B. Lemma 4: the slope of the light cones of a circular metric")
# ----------------------------------------------------------------------------------------------------------
def lemma_edge_test(lower=False, factor=2):
    """Coordinates (t, phi, y1, y2).  V = X a b, W = -X (a+b)/2, rho = X (a-b)/2 with random jets of a > b, X > 0, q."""
    dep = (2, 3)
    b = rjet(4, dep)
    a = rjet(4, dep, b.v + Fr(RNG.randint(1, 9), RNG.randint(1, 4)))
    X = rjet(4, dep, Fr(RNG.randint(1, 9), RNG.randint(1, 4)))
    q12 = rjet(4, dep, rq(2, 2))
    q11 = rjet(4, dep, 1 + q12.v ** 2 + RNG.randint(0, 3))
    q22 = rjet(4, dep, 1 + RNG.randint(1, 3))
    Z = Jet(4, Fr(0))
    g = [[X * a * b, -(X * (a + b)) / 2, Z, Z], [-(X * (a + b)) / 2, X, Z, Z], [Z, Z, q11, q12], [Z, Z, q12, q22]]
    _, _, Ric, _ = einstein(g)
    rho = X * (a - b) / 2
    # Laplacian and inner product of the 2-metric q
    two = lambda J: Jet(2, J.v, J.d[2:], [row[2:] for row in J.h[2:]])
    Q = [[two(q11), two(q12)], [two(q12), two(q22)]]
    _, qi, Gu, _ = curvature(Q)
    s = two(-b if lower else a)
    rr = two(rho)
    r = range(2)
    ip = lambda u, v: sum(qi[i][j] * u.d[i] * v.d[j] for i in r for j in r)
    lap = sum(qi[i][j] * (s.h[i][j] - sum(Gu[k][i][j] * s.d[k] for k in r)) for i in r for j in r)
    lhs = rr.v * lap + ip(rr, s)                                                                  # div(rho grad s)
    k = [Fr(1), b.v if lower else a.v, Fr(0), Fr(0)]
    return lhs == bil(Ric, k, k) + factor * rr.v * ip(s, s) / (a.v - b.v)


check("div(rho grad a) = Ric(k,k) + 2 rho |grad a|^2/(a-b), k = d_t + a d_phi, at 40 random rational 2-jets",
      all(lemma_edge_test() for _ in range(40)))
check("the same for -b and k = d_t + b d_phi",
      all(lemma_edge_test(lower=True) for _ in range(40)))
a_, b_, r_, th2, D_, Rk = gens(6)
# a = tan(theta+), b = tan(theta-), cot(delta) = (1+ab)/(a-b); D_ = div(rho grad theta+), th2 = |grad theta+|^2, r_ = rho
lhs = (1 + a_ * a_) * D_ + 2 * a_ * (1 + a_ * a_) * r_ * th2                                      # div(rho grad tan theta+)
# D_ (1+a^2)(a-b) := Ric(k,k)(a-b) + 2 (1+ab)(1+a^2) rho |grad theta+|^2 (the angular form, cleared of denominators)
ang = Rk * (a_ - b_) + 2 * (1 + a_ * b_) * (1 + a_ * a_) * r_ * th2
rhs = Rk * (a_ - b_) + 2 * r_ * (1 + a_ * a_) ** 2 * th2
check("angular form: div(rho grad theta) = Ric(K,K) + 2 rho cot(delta)|grad theta|^2 is equivalent to it",
      not (ang + 2 * a_ * (1 + a_ * a_) * r_ * th2 * (a_ - b_) - rhs).c)

# ----------------------------------------------------------------------------------------------------------
print("C. Theorem 3(a): the time machine on R^4")
# ----------------------------------------------------------------------------------------------------------
LAM = 80
x, y, z, tau = gens(4)                                                                            # tau = (1+r^2)^(-1/2)
S_ = 1 + x * x + y * y + z * z


def D3(p, i):
    """d/dx_i in Q[x,y,z,tau] with d tau/dx_i = -x_i tau^3."""
    return p.diff(i) - (x, y, z)[i] * tau ** 3 * p.diff(3)


def is_zero(p):
    """Exact zero test modulo tau^2 (1+r^2) = 1 (1+r^2 is not a square, so 1 and tau are independent)."""
    for par in (0, 1):
        part = {}
        for k, v in p.c.items():
            if k[3] % 2 == par:
                part.setdefault(k[3], {})[k[:3] + (0,)] = v
        if part:
            top = max(part)
            s = P.of(0)
            for j, c in part.items():
                s = s + P(c) * S_ ** ((top - j) // 2)
            if s.c:
                return False
    return True


w_a = [-y * tau ** 3, x * tau ** 3, tau ** 4]                                                     # omega / lambda


def curl(v):
    return [D3(v[2], 1) - D3(v[1], 2), D3(v[0], 2) - D3(v[2], 0), D3(v[1], 0) - D3(v[0], 1)]


B_ = curl(w_a)
C_ = curl(B_)
q_ = x * x + y * y + z * z
zz = z * z
# s^6 |B|^2/lam^2 = D = s[(2-q)^2 + 12 q w + 3 q^2 w] + 16 q (1-w),  with q w = z^2
Dpol = S_ * ((2 - q_) ** 2 + 12 * zz + 3 * q_ * zz) + 16 * (q_ - zz)
# s^12 |curl B|^2/lam^2 = C = 225 q (1-w) s^5 + 16 s^4 [(2-4q)^2 + 24 q w - 12 q^2 w]
Cpol = 225 * (q_ - zz) * S_ ** 5 + 16 * S_ ** 4 * ((2 - 4 * q_) ** 2 + 24 * zz - 12 * q_ * zz)
check("|B|^2 = lam^2 (1+r^2)^-6 D as an identity", is_zero(sum((b * b for b in B_), P.of(0)) - tau ** 12 * Dpol))
check("|curl B|^2 = lam^2 (1+r^2)^-12 C as an identity",
      is_zero(sum((c * c for c in C_), P.of(0)) - tau ** 24 * Cpol))
s, = gens(1)
q1 = s - 1
D0, D1 = s * (2 - q1) ** 2 + 16 * q1, s * ((2 - q1) ** 2 + 12 * q1 + 3 * q1 ** 2)                  # w = 0, w = 1
C0 = 225 * q1 * s ** 5 + 16 * s ** 4 * (2 - 4 * q1) ** 2
C1 = 16 * s ** 4 * ((2 - 4 * q1) ** 2 + 24 * q1 - 12 * q1 ** 2)
check("at w = 1: D = 4 s^3 and C = 64 s^6", not (D1 - 4 * s ** 3).c and not (C1 - 64 * s ** 6).c)
check("at w = 0: 5 (D - 3/5 s^3) = 2s^3 - 30s^2 + 125s - 80 > 0 for all s >= 1",
      not (5 * D0 - 3 * s ** 3 - (2 * s ** 3 - 30 * s ** 2 + 125 * s - 80)).c
      and positive_on(coeffs(2 * s ** 3 - 30 * s ** 2 + 125 * s - 80), Fr(1)))
check("at w = 0: 481 s^6 - C = s^4 (993 s - 576) > 0 for all s >= 1",
      not (481 * s ** 6 - C0 - s ** 4 * (993 * s - 576)).c and 993 - 576 > 0)
ratio = Fr(4 * 481 * 25, 9 * LAM ** 2)
check("481 s^2 - 993 s + 576 has negative discriminant, so curl B has no zeros", 993 ** 2 - 4 * 481 * 576 < 0)
check("hence |curl B|^2 <= %.4f (|B|^2/2)^2 < (|B|^2/2)^2 at lam = 80" % ratio, ratio < 1)


def pt():
    """Random rational point with 1+r^2 a rational square (stereographic projection of the hyperboloid)."""
    while True:
        a = [Fr(RNG.randint(-7, 7), 8) for _ in range(3)]
        n2 = sum(t * t for t in a)
        if n2 < 1:
            return [2 * t / (1 - n2) for t in a], (1 - n2) / (1 + n2)                             # point, tau


def metric_a(p, t0, lam, circular=False):
    X, Y, Z = (var(4, i + 1, p[i]) for i in range(3))
    sq = X * X + Y * Y + Z * Z + 1
    s0 = sq.v
    tj = sq.f(t0, -t0 / (2 * s0), 3 * t0 / (4 * s0 * s0))                                         # (1+r^2)^(-1/2)
    t3 = tj * tj * tj
    w = [-(Y * t3) * lam, X * t3 * lam, tj * t3 * (0 if circular else lam)]
    one, zero = Jet(4, Fr(1)), Jet(4, Fr(0))
    h = [[one if i == j else zero for j in range(3)] for i in range(3)]
    return stationary(one, w, h), w


def evp(pol, p, t0):
    val = Fr(0)
    for k, v in pol.c.items():
        val += v * p[0] ** k[0] * p[1] ** k[1] * p[2] ** k[2] * t0 ** k[3]
    return val


def check_a(lam=LAM, n=14):
    ok, margins = True, []
    for _ in range(n):
        p, t0 = pt()
        g, w = metric_a(p, t0, lam)
        _, _, Ric, G = einstein(g)
        e = [[Fr(1), Fr(0), Fr(0), Fr(0)]] + [[-w[i].v] + [Fr(int(j == i)) for j in range(3)] for i in range(3)]
        P.nv = 4
        B = [lam * evp(b, p, t0) for b in B_]
        C = [lam * evp(c, p, t0) for c in C_]
        B2 = sum(b * b for b in B)
        ok &= bil(G, e[0], e[0]) == 3 * B2 / 4
        ok &= all(bil(G, e[0], e[i + 1]) == -C[i] / 2 for i in range(3))
        ok &= all(bil(G, e[i + 1], e[j + 1]) == (B2 / 4 if i == j else 0) - B[i] * B[j] / 2
                  for i in range(3) for j in range(3))
        margins.append(sum(c * c for c in C) / (B2 * B2 / 4))
    return ok, max(margins)


ok, mg = check_a()
check("Einstein tensor of the metric by brute force = formulas of the paper at 14 rational points", ok)
check("|curl B| < |B|^2/2 at these points (largest squared ratio %.4f)" % float(mg), mg < ratio)
check("circle x^2+y^2=1, z=0: one lap changes t by 2 pi (1 - 80/2^(3/2)) = %.1f < 0" % (2 * math.pi * (1 - 80 / 2 ** 1.5)),
      80 ** 2 > 8)
rho0 = 3 * 4 * LAM ** 2 / (32 * math.pi)                                                          # energy density at r=0, length unit a
ly = 9.4607e15
check("energy density at the centre 3|B|^2/(32 pi) = %.0f a^-2, i.e. %.3f kg/m^3 for a = 1 light year"
      % (rho0, rho0 * 1.34664e27 / ly ** 2), abs(rho0 - 763.94) < 0.1)

# ----------------------------------------------------------------------------------------------------------
print("D. Theorem 3(b): the traversable wormhole")
# ----------------------------------------------------------------------------------------------------------
KAP = 16


def metric_b(R0, R1, R2, sn, cs, lam):
    """Coordinates (t, l, theta, phi); R(l) has the arbitrary 2-jet (R0, R1, R2)."""
    R = Jet(4, R0)
    R.d = [Fr(0), R1, Fr(0), Fr(0)]
    R.h[1][1] = R2
    th = var(4, 2, Fr(0))
    S, C = th.f(sn, cs, -sn), th.f(cs, -sn, -cs)
    zero, one = Jet(4, Fr(0)), Jet(4, Fr(1))
    R2_, S2 = R * R, S * S
    w = [C / (R2_ * R2_) * lam, zero, S2 / R * lam]
    h = [[one, zero, zero], [zero, R2_, zero], [zero, zero, R2_ * S2]]
    return stationary(one, w, h), w


def check_b(n=12):
    ok = True
    for _ in range(n):
        m = Fr(RNG.randint(1, 9), RNG.randint(1, 9))
        sn, cs = 2 * m / (1 + m * m), (1 - m * m) / (1 + m * m) * RNG.choice((1, -1))
        R, R1, R2 = Fr(RNG.randint(1, 9), RNG.randint(1, 4)), rq(), rq()
        lam = Fr(RNG.randint(1, 9))
        g, w = metric_b(R, R1, R2, sn, cs, lam)
        _, _, Ric, G = einstein(g)
        fr = [Fr(1), 1 / R, 1 / (R * sn)]
        e = [[Fr(1), Fr(0), Fr(0), Fr(0)]]
        e += [[-w[i].v * fr[i]] + [fr[i] if j == i else Fr(0) for j in range(3)] for i in range(3)]
        B = [lam * 2 * cs / R ** 3, lam * R1 * sn / R ** 3, lam * sn / R ** 5]
        C = [lam * 2 * cs / R ** 6, lam * 4 * sn * R1 / R ** 6, lam * sn * (R * R2 + 2 * (1 - R1 * R1)) / R ** 4]
        B2 = sum(b * b for b in B)
        Gh = [-(1 - R1 * R1) / R ** 2, R2 / R, R2 / R]
        ok &= bil(G, e[0], e[0]) == -2 * R2 / R + (1 - R1 * R1) / R ** 2 + 3 * B2 / 4
        ok &= all(bil(G, e[0], e[i + 1]) == -C[i] / 2 for i in range(3))
        ok &= all(bil(G, e[i + 1], e[j + 1]) == (Gh[i] + B2 / 4 if i == j else 0) - B[i] * B[j] / 2
                  for i in range(3) for j in range(3))
    return ok


check("Einstein tensor for arbitrary R(l) by brute force = formulas of the paper at 12 random rational jets", check_b())
l, R = gens(2)
# R^4 = 1 + l^4 gives R' = l^3/R^3 and R'' = 3 l^2/R^7; x = l^2/R^2, 1/R^4 = 1 - x^2
check("R^4 = 1+l^4: R'' R^7 = 3 l^2 (R^4 - l^4) = 3 l^2 on the curve",
      not ((3 * l ** 2 * R ** 4 - 3 * l ** 6) - 3 * l ** 2 * (R ** 4 - l ** 4)).c)
x1, = gens(1)
A_num, A_den = 1 + x1 + x1 ** 2, 1 + x1                                                            # A = R^4 (1 - R'^2)
check("(1 - x^3)(1 + x) = A_num (1 - x^2)", not ((1 - x1 ** 3) * A_den - A_num * (1 - x1 ** 2)).c)
beta = 1 - x1 ** 2 + x1 ** 3
check("1 - x^2 + x^3 >= 23/27 on [0,1]: 27(...)-23 = (3x-2)^2 (3x+1)",
      not (27 * beta - 23 - (3 * x1 - 2) ** 2 * (3 * x1 + 1)).c)
# g(x) = 16 x^3 + (1-x^2)(2A+3x)^2 = 16 x^3 + (1-x)(2+5x+5x^2)^2/(1+x)
poly18 = (18 - 16 * x1 ** 3) * (1 + x1) - (1 - x1) * (2 + 5 * x1 + 5 * x1 ** 2) ** 2
target = 25 * x1 ** 5 + 9 * x1 ** 4 - 21 * x1 ** 3 - 25 * x1 ** 2 + 2 * x1 + 14
check("(18 - g)(1+x) = 25x^5 + 9x^4 - 21x^3 - 25x^2 + 2x + 14 > 0 on [0,1]",
      not (poly18 - target).c and positive_on(coeffs(target), Fr(0), Fr(1)))
# 2A+3x = (2+5x+5x^2)/(1+x)
check("2A + 3x = (2+5x+5x^2)/(1+x)", not (2 * A_num + 3 * x1 * A_den - (2 + 5 * x1 + 5 * x1 ** 2)).c)
check("max(6x, 9x-A) <= 15/2 on [0,1]: (15/2 - 9x)(1+x) + A_num >= 0",
      positive_on(coeffs((Fr(15, 2) + Fr(1, 1000) - 9 * x1) * A_den + A_num), Fr(0), Fr(1)))
# exact form of the last inequality at x = 1 is an equality: factor it out
lastp = (Fr(15, 2) - 9 * x1) * A_den + A_num
fact = (1 - x1) * (8 * x1 + Fr(17, 2))
check("(15/2 - 9x)(1+x) + 1 + x + x^2 = (1-x)(8x + 17/2)", not (lastp - fact).c)
lhs2 = Fr(KAP ** 2 * 23, 54)
check("at lam = 16: |b|^2/2 - |c| >= 16^2*23/54 - 16 sqrt(18) = %.1f > 15/2" % (float(lhs2) - 16 * math.sqrt(18)),
      lhs2 > Fr(15, 2) and (lhs2 - Fr(15, 2)) ** 2 > 18 * KAP ** 2)
check("throat equator: one lap changes t by 2 pi - 32 pi = %.1f < 0" % (-30 * math.pi), 2 - 2 * KAP < 0)

# ----------------------------------------------------------------------------------------------------------
print("E. Theorem 4: dipole on Schwarzschild and dust layer")
# ----------------------------------------------------------------------------------------------------------
def dipole(pr=None):
    """Momentum density of -f (dt + P sin^2 dphi)^2 + dR^2/f + R^2 dOmega^2, f = 1-2m/R, P = lam/(R-2m)."""
    m = Fr(RNG.randint(-9, 9), RNG.randint(1, 5))
    R0 = 2 * abs(m) + Fr(RNG.randint(1, 20), RNG.randint(1, 5))
    u = Fr(RNG.randint(1, 9), RNG.randint(1, 9))
    sn, cs = 2 * u / (1 + u * u), (1 - u * u) / (1 + u * u)
    lam = Fr(RNG.randint(1, 50))
    Rj, th = var(4, 1, R0), var(4, 2, Fr(0))
    S = th.f(sn, cs, -sn)
    one, zero = Jet(4, Fr(1)), Jet(4, Fr(0))
    f = one - (2 * m) / Rj
    Pj = lam / (Rj - 2 * m) if pr is None else lam / (Rj * Rj)
    w = [zero, zero, Pj * S * S]
    h = [[1 / f, zero, zero], [zero, Rj * Rj, zero], [zero, zero, Rj * Rj * S * S]]
    _, _, Ric, G = einstein(stationary(f, w, h))
    e = [[-w[i].v] + [Fr(int(j == i)) for j in range(3)] for i in range(3)]
    e0 = [Fr(1), Fr(0), Fr(0), Fr(0)]
    mom = [bil(G, e0, v) for v in e]
    # B = *d(omega): components 2 P cos/R^2 along e_R and -P' sqrt(f) sin/R along e_theta; energy density 3/4 N^2 B^2
    B2 = (2 * Pj.v * cs / R0 ** 2) ** 2 + (Pj.d[1] * sn / R0) ** 2 * f.v
    return all(v == 0 for v in mom), bil(G, e0, e0) == f.v * (3 * f.v * B2 / 4)


res = [dipole() for _ in range(15)]
check("omega = lam sin^2(theta) dphi/(R-2m) on Schwarzschild (any real m) has zero momentum density", all(r[0] for r in res))
check("its Einstein tensor has energy density 3/4 N^2 |B|^2", all(r[1] for r in res))


class Dual:
    """a + b eps, eps^2 = 0, over Fraction."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=Fr(0)):
        self.a, self.b = Fr(a), Fr(b)

    @staticmethod
    def of(o):
        return o if isinstance(o, Dual) else Dual(o)

    def __add__(self, o):
        o = Dual.of(o)
        return Dual(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Dual.of(o))

    def __rsub__(self, o):
        return Dual.of(o) - self

    def __mul__(self, o):
        o = Dual.of(o)
        return Dual(self.a * o.a, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __rtruediv__(self, o):
        o = Dual.of(o)
        return Dual(o.a / self.a, o.b / self.a - o.a * self.b / self.a ** 2)

    def __truediv__(self, o):
        return Dual.of(o).__rtruediv__(self)

    def __eq__(self, o):
        o = Dual.of(o)
        return self.a == o.a and self.b == o.b

    def __abs__(self):
        return abs(self.a)

    def __lt__(self, o):
        return self.a < Dual.of(o).a

    def __gt__(self, o):
        return self.a > Dual.of(o).a


def newton():
    """g = -(1 - eps psi)^2 (dt + eps^2 ..)^2 + (1 + 2 eps psi) delta to first order in eps."""
    psi = rjet(4, (1, 2, 3))
    J = Jet(4, Dual(1, -psi.v), [Dual(0, -d) for d in psi.d], [[Dual(0, -a) for a in row] for row in psi.h])
    one, zero = Jet(4, Dual(1)), Jet(4, Dual(0))
    conf = one - (J - one) * 2
    h = [[conf if i == j else zero for j in range(3)] for i in range(3)]
    _, _, _, G = einstein(stationary(J * J, [zero] * 3, h))
    lap = sum(psi.h[i][i] for i in (1, 2, 3))
    return all(G[a][b] == Dual(0, -2 * lap if a == b == 0 else 0) for a in range(4) for b in range(4))


check("linearised layer: N = 1 - eps psi, h = (1 + 2 eps psi) delta has G = -2 eps Laplace(psi) dt^2 + O(eps^2)",
      all(newton() for _ in range(6)))

# ----------------------------------------------------------------------------------------------------------
print("F. Lemma 2: algebra of the energy conditions")
# ----------------------------------------------------------------------------------------------------------
def lemma_cones(n=400):
    """G = 3/4 b^2 u u + (stress b^2/4 - b b/2) + momentum c/2 with |c| <= b^2/2: DEC and SEC on random causal vectors."""
    ok = True
    for _ in range(n):
        b = [rq(9, 3) for _ in range(3)]
        b2 = sum(t * t for t in b)
        if b2 == 0:
            continue
        m = [Fr(RNG.randint(-9, 9), 9) for _ in range(2)]
        dd = 1 + m[0] ** 2 + m[1] ** 2
        dirc = [2 * m[0] / dd, 2 * m[1] / dd, (dd - 2) / dd]                                       # rational unit vector
        c = [t * b2 / 2 for t in dirc]                                                             # extreme case |c| = b^2/2
        m = [Fr(RNG.randint(-9, 9), 9) for _ in range(2)]
        dd = 1 + m[0] ** 2 + m[1] ** 2
        v = Fr(RNG.randint(0, 6), 6)
        nn = [v * 2 * m[0] / dd, v * 2 * m[1] / dd, v * (dd - 2) / dd]                             # |n| = v <= 1
        G = [[Fr(0)] * 4 for _ in range(4)]
        G[0][0] = 3 * b2 / 4
        for i in range(3):
            G[0][i + 1] = G[i + 1][0] = c[i] / 2
            for j in range(3):
                G[i + 1][j + 1] = (b2 / 4 if i == j else 0) - b[i] * b[j] / 2
        k = [Fr(1)] + nn
        J = [sum(G[a][e] * k[e] for e in range(4)) for a in range(4)]                             # J_a = G(k, .)
        ok &= J[0] >= 0 and J[0] ** 2 >= sum(t * t for t in J[1:])                                 # -G(k,.) future causal
        tr = -G[0][0] + sum(G[i][i] for i in (1, 2, 3))
        ok &= bil(G, k, k) - tr * (-1 + v * v) / 2 >= 0                                            # Ric(k,k) >= 0
    return ok


check("|curl B| = |B|^2/2 still satisfies DEC and SEC (400 random rational cases)", lemma_cones())

# ----------------------------------------------------------------------------------------------------------
print("G. Section 8.1: the matter of metric (a)")
# ----------------------------------------------------------------------------------------------------------
def maxwell_part(factor=Fr(1, 2)):
    """F = factor * d(omega) in metric (a) at a rational point: Maxwell tensor and divergence, in coordinates.
    Returns (stress of the rest zero?, div F = 8 pi P?, energy density of the rest = |B|^2/2 and its current?)."""
    p, t0 = pt()
    g, w = metric_a(p, t0, LAM)
    g0, gi, _, G = einstein(g)
    r4 = range(4)
    dw = lambda i, j: w[j].d[i + 1] - w[i].d[j + 1]                                               # (d omega)_ij
    ddw = lambda i, j, k: w[j].h[i + 1][k] - w[i].h[j + 1][k]                                     # d_k of it, k in 0..3
    F = [[Fr(0)] * 4 for _ in r4]
    dF = [[[Fr(0)] * 4 for _ in r4] for _ in r4]
    for i in range(3):
        for j in range(3):
            F[i + 1][j + 1] = factor * dw(i, j)
            dF[i + 1][j + 1] = [factor * ddw(i, j, k) for k in r4]
    # inverse metric: g^tt = -1 + |w|^2, g^ti = -w_i, g^ij = delta_ij; det g = -1
    ginv = [[None] * 4 for _ in r4]
    dginv = [[[Fr(0)] * 4 for _ in r4] for _ in r4]
    ginv[0][0] = -1 + sum(a.v ** 2 for a in w)
    dginv[0][0] = [2 * sum(a.v * a.d[k] for a in w) for k in r4]
    for i in range(3):
        ginv[0][i + 1] = ginv[i + 1][0] = -w[i].v
        dginv[0][i + 1] = dginv[i + 1][0] = [-w[i].d[k] for k in r4]
        for j in range(3):
            ginv[i + 1][j + 1] = Fr(int(i == j))
    ok_inv = ginv == gi
    # div^a = d_b (g^am g^bn F_mn), because sqrt(-det g) = 1
    div = []
    for a in r4:
        t = Fr(0)
        for b in r4:
            for m in r4:
                for n in r4:
                    t += dginv[a][m][b] * ginv[b][n] * F[m][n] + ginv[a][m] * dginv[b][n][b] * F[m][n]
                    t += ginv[a][m] * ginv[b][n] * dF[m][n][b]
        div.append(t)
    e = [[Fr(1), Fr(0), Fr(0), Fr(0)]] + [[-w[i].v] + [Fr(int(j == i)) for j in range(3)] for i in range(3)]
    P.nv = 4
    B = [LAM * evp(b, p, t0) for b in B_]
    C = [LAM * evp(c, p, t0) for c in C_]
    B2 = sum(b * b for b in B)
    want = [(B2 * e[0][a] + sum(C[i] * e[i + 1][a] for i in range(3))) / 2 for a in r4]           # 8 pi P^a
    # 8 pi T_em = 2 (F_am F_b^m - g_ab F^2/4)
    Fm = [[sum(ginv[m][n] * F[b][n] for n in r4) for m in r4] for b in r4]                        # F_b^m
    FF = [[sum(F[a][m] * Fm[b][m] for m in r4) for b in r4] for a in r4]
    F2 = sum(ginv[a][b] * FF[a][b] for a in r4 for b in r4)
    rest = [[G[a][b] - 2 * (FF[a][b] - g0[a][b] * F2 / 4) for b in r4] for a in r4]
    stress0 = all(bil(rest, e[i], e[j]) == 0 for i in (1, 2, 3) for j in (1, 2, 3))
    dens = bil(rest, e[0], e[0]) == B2 / 2 and all(bil(rest, e[0], e[i + 1]) == -C[i] / 2 for i in range(3))
    return ok_inv and stress0, div == want, dens


res = [maxwell_part() for _ in range(8)]
check("G - 8 pi T(Maxwell field d(omega)/2) has no stresses, density |B|^2/2 and current curl B/2", all(r[0] and r[2] for r in res))
check("div F = 4 pi J with J = 2P, P = (|B|^2, curl B)/16 pi, by brute force at 8 rational points", all(r[1] for r in res))
check("control: with F = d(omega) instead of d(omega)/2 stresses remain", not maxwell_part(Fr(1))[0])


def strings():
    """Density E and current j = v E/(1+v^2) without stress, seen by an observer with velocity v along j."""
    v, j = Fr(RNG.randint(1, 19), 20), Fr(RNG.randint(1, 40), RNG.randint(1, 9))
    E = j * (1 + v * v) / v
    g2 = 1 / (1 - v * v)
    dens, cur, press = g2 * (E - 2 * v * j), g2 * ((1 + v * v) * j - v * E), g2 * (v * v * E - 2 * v * j)
    return cur == 0 and dens == j / v and press == -v * j and dens * -press == j * j


check("strings: the comoving observer finds no current, density j/v and tension v j (100 cases)", all(strings() for _ in range(100)))

# ----------------------------------------------------------------------------------------------------------
print("H. Controls")
# ----------------------------------------------------------------------------------------------------------
check("wrong sign of R(e0,ei) in Lemma 1 is rejected", not all(lemma1_test(sign=-1) for _ in range(3)))
check("wrong factor in Lemma 4 is rejected", not all(lemma_edge_test(factor=1) for _ in range(3)))
check("dipole lam/R^2 on Schwarzschild is rejected (momentum density not zero)", not all(dipole(pr=1)[0] for _ in range(5)))


def nec_at(p, t0, lam, circular=False):
    """Smallest Ric(k,k) over the null vectors k = e0 +- (unit vector along curl B)."""
    g, w = metric_a(p, t0, lam, circular)
    _, _, Ric, _ = einstein(g)
    e = [[-w[i].v] + [Fr(int(j == i)) for j in range(3)] for i in range(3)]
    out = []
    for i in range(3):
        for sg in (1, -1):
            out.append(bil(Ric, *(2 * [[1 + sg * e[i][0]] + [sg * c for c in e[i][1:]]])))
    return min(out)


origin = ([Fr(0)] * 3, Fr(1))
check("metric (a) with lam = 13/5 has a closed causal curve and violates the null energy condition at r = 0",
      Fr(13, 5) ** 2 * Fr(1, 2) > Fr(27, 8) and nec_at(*origin, Fr(13, 5)) < 0)
# circular version (no dz term): B vanishes on the ring r^2 = 2, z = 0.  Rational points (p, 0, 0) with 1+p^2 a square and
# p^2 close to 2; there the azimuthal direction is e_y
worst = []
for num in range(200, 216):
    m1 = Fr(num, 400)
    p1, t1 = 2 * m1 / (1 - m1 * m1), (1 - m1 * m1) / (1 + m1 * m1)
    if abs(p1 * p1 - 2) < Fr(1, 25):
        worst.append(nec_at([p1, Fr(0), Fr(0)], t1, Fr(80), circular=True))
check("metric (a) without the dz term (circular, lam = 80) violates the null energy condition near r^2 = 2, z = 0"
      " (%d points)" % len(worst), len(worst) > 0 and min(worst) < 0)
P.nv = 4
bad = 0
for num in range(40, 78):
    m1 = Fr(num, 80)
    p = [2 * m1 / (1 - m1 * m1), Fr(0), Fr(0)]
    t0 = (1 - m1 * m1) / (1 + m1 * m1)
    B2 = 2500 * sum(evp(b, p, t0) ** 2 for b in B_)
    bad += 2500 * sum(evp(c, p, t0) ** 2 for c in C_) > B2 * B2 / 4
check("lam = 50 is too small for the criterion |curl B| < |B|^2/2 (fails at %d of 38 equatorial points)" % bad, bad > 0)

# ----------------------------------------------------------------------------------------------------------
print("I. Illustration in floating point: dust layer with exact Kerr exterior (Theorem 4)")
# ----------------------------------------------------------------------------------------------------------
def simpson(f, a, b, n=200):
    if b <= a:
        return 0.0
    hh = (b - a) / n
    return hh / 3 * (f(a) + f(b) + sum((4 if i % 2 else 2) * f(a + i * hh) for i in range(1, n)))


def sig0(r):
    return math.exp(-1 / (r - .25) - 1 / (1 - r)) if .2505 < r < .9995 else 0.0


ZN = 4 * math.pi * simpson(lambda t: sig0(t) * t * t, .25, 1.0, 2000)
KP = 4 * math.pi * simpson(lambda t: sig0(t) / ZN * t, .25, 1.0, 2000)


def step(t):
    def b(u):
        if u < 2e-3:
            return 0.0, 0.0, 0.0
        e = math.exp(-1 / u)
        return e, e / u ** 2, e * (1 / u ** 4 - 2 / u ** 3)
    a, a1, a2 = b(t)
    c, c1, c2 = b(1 - t)
    s0, s1, s2 = a + c, a1 - c1, a2 + c2
    v = a / s0
    v1 = (a1 - v * s1) / s0
    return v, v1, (a2 - 2 * v1 * s1 - v * s2) / s0


def layer(M, a, mu, lamc, eps, npts):
    """Smallest (energy density minus flux)/(energy density) and Ric(v,v)/(energy density) in the layer; |G| outside."""
    worst_dec = worst_sec = 1e9
    outside = 0.0
    for i in range(npts):
        r0 = .28 + .75 * i / (npts - 1)
        c0 = RNG.uniform(-.95, .95)
        sg = lambda t: mu * sig0(t) / ZN
        s0 = sg(r0)
        m_in = 4 * math.pi * simpson(lambda t: sg(t) * t * t, .25, min(r0, 1.0))
        rest = 4 * math.pi * simpson(lambda t: sg(t) * t * t, r0, 1.0)
        p_out = 4 * math.pi * simpson(lambda t: sg(t) * t, r0, 1.0)
        p_in = 4 * math.pi * simpson(lambda t: sg(t) * t, .25, min(r0, 1.0))
        X, T = var(4, 1, r0), var(4, 2, math.acos(c0))
        sn = math.sin(T.v)
        S, C = T.f(sn, c0, -sn), T.f(c0, -sn, -c0)
        one, zero = Jet(4, 1.0), Jet(4, 0.0)
        pE = X.f(-rest / r0 + p_out, rest / r0 ** 2, -2 * rest / r0 ** 3 - 4 * math.pi * s0)
        pI = X.f(m_in / r0 - p_in, -m_in / r0 ** 2, 2 * m_in / r0 ** 3 - 4 * math.pi * s0)
        sq = lambda j: j.f(math.sqrt(j.v), .5 / math.sqrt(j.v), -.25 * j.v ** -1.5)
        m, A = eps * M, eps * a
        rb = X + m
        Sg = rb * rb + A * A * C * C
        Dl = rb * rb - 2 * m * rb + A * A
        ff = (Sg - 2 * m * rb) / Sg
        NE, wE = sq(ff), 2 * m * A * rb * S * S / (Sg - 2 * m * rb)
        hE = [Sg / Dl, Sg, Dl * S * S / ff]
        zc = 1 + eps * KP * mu
        u = eps * (M - mu) / 2 / zc / X
        NI = (1 - eps * KP * mu) * (1 - u) / (1 + u)
        q4 = zc * zc * (1 + u) * (1 + u) * (1 + u) * (1 + u)
        wI = eps * eps * lamc / zc * S * S / (X * (1 - u) * (1 - u))
        fl = [one, X * X, X * X * S * S]
        hI = [q4 * t for t in fl]
        k0, k1, k2 = (0., 0., 0.) if r0 <= .5 else (1., 0., 0.) if r0 >= .75 else step((r0 - .5) / .25)
        ch = X.f(k0, k1 * 4, k2 * 16)
        N = NI - eps * pI + ch * (NE - eps * pE - NI + eps * pI)
        hd = [hI[j] + 2 * eps * pI * fl[j] + ch * (hE[j] + 2 * eps * pE * fl[j] - hI[j] - 2 * eps * pI * fl[j])
              for j in range(3)]
        w3 = wI + ch * (wE - wI)
        h = [[hd[i_] if i_ == j else zero for j in range(3)] for i_ in range(3)]
        _, _, Ric, G = einstein(stationary(N * N, [zero, zero, w3], h))
        nr = [1 / math.sqrt(hd[j].v) for j in range(3)]
        e = [[1 / N.v, 0., 0., 0.]] + [[-(w3.v if j == 2 else 0.) * nr[j]] + [nr[j] if q == j else 0. for q in range(3)]
                                       for j in range(3)]
        Gf = [[bil(G, e[p], e[q]) for q in range(4)] for p in range(4)]
        Rf = [[bil(Ric, e[p], e[q]) for q in range(4)] for p in range(4)]
        if r0 > 1.0:
            outside = max(outside, max(abs(v) for row in Gf for v in row))
        if 8 * math.pi * eps * s0 < 1e-9:
            continue
        for j in range(60):                                                                        # directions on a spiral
            cz = 1 - (2 * j + 1) / 60
            sz, ph = math.sqrt(1 - cz * cz), 2.399963 * j
            for v in (0., .5, 1.):
                k = [1., v * sz * math.cos(ph), v * sz * math.sin(ph), v * cz]
                J = [sum(Gf[p][q] * k[q] for q in range(4)) for p in range(4)]
                worst_dec = min(worst_dec, (J[0] - math.sqrt(sum(t * t for t in J[1:]))) / Gf[0][0])
                worst_sec = min(worst_sec, bil(Rf, k, k) / Gf[0][0])
    return worst_dec, worst_sec, outside


for M, a in ((0., 0.), (1., .9), (-1., 2.)):
    d, sec, out = layer(M, a, 1.0, 100., 1e-4, 45)
    check("exterior Kerr M=%+.0f a=%.1f, layer radius 10^4: DEC margin %+.2f, SEC margin %+.2f, |G| outside %.0e"
          % (M, a, d, sec, out), d > 0 and sec > 0 and out < 1e-10)

print("-" * 100)
print("%d of %d checks passed in %.1f s" % (sum(RESULTS), len(RESULTS), time.time() - T0))
sys.exit(0 if all(RESULTS) else 1)
