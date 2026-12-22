#!/usr/bin/env python3
"""Exact checks for "Partition function zeros of ferromagnetic classical rotors with any number of
components are purely imaginary".

Standard library only.  All arithmetic is rational (fractions.Fraction); nothing is decided in floating point.

    python3 verify_lee_yang.py            run all parts (several processes)
    python3 verify_lee_yang.py 7 9        run only parts 7 and 9
    python3 verify_lee_yang.py -j 1       run all parts in one process

The proof in the paper does not depend on this script.  The script checks the algebraic identities used in
the proof, the finite statements (Theorem 5.1, Corollaries 1.5 and 5.2, Theorem 3.1 on zonal polynomials) on many exact
instances, and the examples and constants quoted in the text.
"""
import sys
import time
import random
from fractions import Fraction as Fr
from math import comb, factorial, lcm
from operator import add as plus
from functools import lru_cache
from itertools import product as cartesian


# ------------------------------------------------------------------------------------------------------
# Gaussian rationals, vectors, polynomials
# ------------------------------------------------------------------------------------------------------
class G:
    """a + b i with rational a, b"""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fr) else Fr(re)
        self.im = im if isinstance(im, Fr) else Fr(im)

    def __add__(self, o):
        o = cx(o)
        return G(self.re + o.re, self.im + o.im)
    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        o = cx(o)
        return G(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return cx(o) - self

    def __mul__(self, o):
        o = cx(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def conj(self):
        return G(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def __truediv__(self, o):
        o = cx(o)
        d = o.abs2()
        p = self * o.conj()
        return G(p.re / d, p.im / d)

    def __rtruediv__(self, o):
        return cx(o) / self

    def __pow__(self, k):
        r = G(1)
        for _ in range(k):
            r = r * self
        return r

    def __eq__(self, o):
        o = cx(o)
        return self.re == o.re and self.im == o.im

    def __bool__(self):
        return bool(self.re) or bool(self.im)

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


def cx(x):
    return x if isinstance(x, G) else G(x)


I = G(0, 1)


def dot(a, b):
    r = G(0)
    for x, y in zip(a, b):
        r = r + cx(x) * y
    return r


def add(*vs):
    return [sum((cx(v[i]) for v in vs), G(0)) for i in range(len(vs[0]))]


def scale(c, v):
    return [cx(c) * x for x in v]


def rq(R, m=9, den=6):
    return Fr(R.randint(-m, m), R.randint(1, den))


def rg(R, m=9, den=6):
    return G(rq(R, m, den), rq(R, m, den))


def solve(A, B):
    """A X = B over the Gaussian rationals (A square, invertible); returns None if singular"""
    n = len(A)
    M = [list(map(cx, A[i])) + list(map(cx, B[i])) for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = G(1) / M[c][c]
        M[c] = [inv * x for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def rank(rows):
    M = [list(map(cx, r)) for r in rows]
    rk = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        p = next((r for r in range(rk, len(M)) if M[r][c]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(rk + 1, len(M)):
            if M[r][c]:
                f = M[r][c] / M[rk][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


def frame(R, n, metric=None, cplx=False):
    """rows f_0..f_{n-1} with f_i^T M f_j = M_ij, M = metric (default identity), by the Cayley transform"""
    M = metric or [1] * n
    while True:
        S = [[G(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                x = rg(R, 4, 3) if cplx else G(rq(R, 4, 3))
                S[i][j], S[j][i] = x, -x
        A = [[cx(M[i]) * S[i][j] for j in range(n)] for i in range(n)]
        minus = [[cx(i == j) * 1 - A[i][j] for j in range(n)] for i in range(n)]
        plus = [[cx(i == j) * 1 + A[i][j] for j in range(n)] for i in range(n)]
        O = solve(plus, minus)
        if O is None:
            continue
        rows = [[O[i][j] for i in range(n)] for j in range(n)]     # columns of O
        ok = all(sum((cx(M[k]) * rows[a][k] * rows[b][k] for k in range(n)), G(0)) == (M[a] if a == b else 0)
                 for a in range(n) for b in range(n))
        assert ok
        return rows


# polynomials on C^D : dict {exponent tuple: coefficient}
def rand_poly(R, D, deg, terms):
    P = {}
    for _ in range(terms):
        k = R.randint(0, deg)
        e = [0] * D
        for _ in range(k):
            e[R.randrange(D)] += 1
        P[tuple(e)] = rg(R, 5, 3)
    return P


def pdiff(P, i):
    r = {}
    for e, c in P.items():
        if e[i]:
            f = list(e)
            f[i] -= 1
            r[tuple(f)] = r.get(tuple(f), G(0)) + c * e[i]
    return r


def peval(P, s):
    r = G(0)
    for e, c in P.items():
        t = c
        for x, k in zip(s, e):
            if k:
                t = t * cx(x) ** k
        r = r + t
    return r


def euler(P):
    return {e: c * sum(e) for e, c in P.items() if sum(e)}


def lap_sphere(P, s, D):
    """(sum d_j^2 - E^2 - (D-2)E) P at s, formula (2.8)"""
    r = G(0)
    for i in range(D):
        r = r + peval(pdiff(pdiff(P, i), i), s)
    E1 = euler(P)
    return r - peval(euler(E1), s) - (D - 2) * peval(E1, s)


def hess(P, s, a, b, D):
    r = G(0)
    for i in range(D):
        Pi = pdiff(P, i)
        for j in range(D):
            r = r + cx(a[i]) * cx(b[j]) * peval(pdiff(Pi, j), s)
    return r


def grad(P, s, a, D):
    r = G(0)
    for i in range(D):
        r = r + cx(a[i]) * peval(pdiff(P, i), s)
    return r


# ------------------------------------------------------------------------------------------------------
# geometry
# ------------------------------------------------------------------------------------------------------
def X_of(q):
    Q = dot(q, q)
    return 1 + Q, [1 - Q] + [2 * cx(x) for x in q]


def s_of(q):
    X0, X = X_of(q)
    return [x / X0 for x in X]


def omega_gap(h):
    """(Re h_1, (Re h_1)^2 - |Im h_perp|^2);  h in Omega iff both are > 0"""
    h = [cx(x) for x in h]
    return h[0].re, h[0].re ** 2 - sum(x.im ** 2 for x in h[1:])


def in_omega(h):
    a, g = omega_gap(h)
    return a > 0 and g > 0


def pyth(R):
    t = Fr(R.randint(-12, 12), R.randint(1, 9))
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def lie_point(R, d, al, be):
    """q = e^{i theta}(al r1 + i be r2) with a rational orthonormal pair r1, r2; L(q) = al + be"""
    c, s = pyth(R)
    if d == 1:
        assert be == 0
        return [G(c, s) * al], c, s
    f = frame(R, d)
    return [G(c, s) * (f[0][k] * al + I * f[1][k] * be) for k in range(d)], c, s


def rand_dom(R, D, near=False):
    """random exact point of the domain D"""
    d = D - 1
    while True:
        al = Fr(R.randint(0, 40), 40)
        be = Fr(R.randint(0, 40), 40) if d > 1 else Fr(0)
        if al + be < 1 and (not near or al + be > Fr(4, 5)):
            break
    q, _, _ = lie_point(R, d, al, be)
    s = s_of(q)
    assert dot(s, s) == 1 and in_omega(s)
    return s


def part1():
    """Section 2: decomposition (2.1), chart (2.3), formula (2.5), Lemma 2.3, Lemma 2.2"""
    R = random.Random(1)
    n1 = n2 = n3 = n4 = n5 = 0
    for _ in range(300):                                     # decomposition of h in Omega
        D = R.randint(2, 7)
        u = [rq(R) for _ in range(D - 1)]
        v = [rq(R) for _ in range(D - 1)]
        vv = sum(x * x for x in v)
        a = Fr(R.randint(1, 30), 7)
        while a * a <= vv:
            a += 1
        b = rq(R)
        vbar = (a + vv / a) / 2                              # |v| <= vbar < a
        dl = (a - vbar) / (2 * (2 * D - 1))
        ap = a - (2 * D - 1) * dl
        assert ap > vbar and ap ** 2 > vv
        g = [(G(ap), [x / ap for x in v]), (G(dl, b), [Fr(0)] * (D - 1))]
        for i in range(D - 1):
            e = [Fr(int(j == i)) for j in range(D - 1)]
            g.append((G(dl, -u[i] / 2), e))
            g.append((G(dl, u[i] / 2), [-x for x in e]))
        assert all(z.re > 0 and sum(x * x for x in w) <= 1 for z, w in g)
        tot = add(*[scale(z, [G(1)] + [I * x for x in w]) for z, w in g])
        assert tot == [G(a, b)] + [G(x, y) for x, y in zip(u, v)]
        n1 += 1
    for _ in range(300):                                     # chart
        d = R.randint(1, 6)
        q = [rg(R) for _ in range(d)]
        X0, X = X_of(q)
        assert dot(X, X) == X0 * X0
        if X0:
            s = s_of(q)
            assert dot(s, s) == 1 and s[0] != G(-1)
            assert [x / (1 + s[0]) for x in s[1:]] == q
        n2 += 1
    for _ in range(600):                                     # (2.5) and s(q) in Omega <=> L(q) < 1
        d = R.randint(1, 5)
        al = Fr(R.randint(0, 26), 20)
        be = Fr(R.randint(0, 26), 20) if d > 1 else Fr(0)
        if d > 1 and R.random() < .3:
            be = max(Fr(0), 1 - al)
            if al > 1:
                al = Fr(1)
        q, c, s_ = lie_point(R, d, al, be)
        Q = dot(q, q)
        ka = al * al - be * be
        assert Q == G(c, s_) * G(c, s_) * ka
        im2 = sum((x * (1 + Q.conj())).im ** 2 for x in q)
        assert im2 == al ** 2 * (1 - ka) ** 2 * s_ ** 2 + be ** 2 * (1 + ka) ** 2 * c ** 2
        L = al + be
        if 1 + Q:
            s = s_of(q)
            assert in_omega(s) == (L < 1)
            if L == 1:
                r, gap = omega_gap(s)
                assert r >= 0 and gap == 0
                n4 += 1
        n3 += 1
    for _ in range(300):                                     # Lemma 2.2(a) where s.s' is real
        D = R.randint(2, 6)
        s = rand_dom(R, D, near=True)
        t = [s[0].conj()] + [-x.conj() for x in s[1:]]
        assert in_omega(t) and dot(t, t) == 1
        w = dot(s, t)
        assert w.im == 0 and w.re > -1
        t = rand_dom(R, D)
        w = dot(s, t)
        assert w.im != 0 or w.re > -1
        n5 += 1
    return f"{n1} decompositions, {n2} chart points, {n3} Lie-ball points ({n4} on the boundary), {n5} pairs"


def monomials(nv, deg):
    if nv == 1:
        return [(deg,)]
    return [(k,) + r for k in range(deg + 1) for r in monomials(nv - 1, deg - k)]


def part2():
    """Lemma 2.4: 1 and q_j in P_N, 1-jets are onto, dilations act on P_N; dimension of P_N"""
    R = random.Random(2)
    n1 = n2 = 0
    for _ in range(300):
        d = R.randint(1, 5)
        q = [rg(R) for _ in range(d)]
        c = rg(R)
        X0, X = X_of(q)
        Y0, Y = X_of([c * x for x in q])
        assert 2 * Y0 == (1 + c * c) * X0 + (1 - c * c) * X[0]
        assert 2 * Y[0] == (1 - c * c) * X0 + (1 + c * c) * X[0]
        assert Y[1:] == [c * x for x in X[1:]]
        assert X0 + X[0] == 2 and [x / 2 for x in X[1:]] == q
        n1 += 1
    for D, N in [(2, 1), (2, 3), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2)]:
        d = D - 1
        mons = monomials(D + 1, N)
        pts = [[rg(R, 5, 4) for _ in range(d)] for _ in range(2)]
        pts.append([I] + [G(0)] * (d - 1))                   # a point with X_0 = 0
        for q in pts:
            X0, X = X_of(q)
            xx = [X0] + X
            dX = []                                          # derivatives of (X_0, X) in q_j
            for j in range(d):
                row = [2 * q[j], -2 * q[j]] + [G(2 * int(k == j)) for k in range(d)]
                dX.append(row)
            rows = []
            for m in mons:
                val = G(1)
                for x, k in zip(xx, m):
                    val = val * x ** k
                gr = []
                for j in range(d):
                    t = G(0)
                    for i, k in enumerate(m):
                        if k:
                            u = G(k) * dX[j][i]
                            for l, kl in enumerate(m):
                                u = u * xx[l] ** (kl - (l == i))
                            t = t + u
                    gr.append(t)
                rows.append([val] + gr)
            assert rank(rows) == d + 1
            n2 += 1
        dim = comb(N + D - 1, D - 1) + (comb(N + D - 2, D - 1) if N else 0)
        ev = []
        for _ in range(dim + 3):
            q = [rg(R, 5, 4) for _ in range(d)]
            X0, X = X_of(q)
            row = []
            for m in mons:
                val = G(1)
                for x, k in zip([X0] + X, m):
                    val = val * x ** k
                row.append(val)
            ev.append(row)
        assert rank(ev) == dim
        # parameter counts in Lemma 3.2 (real dimensions)
        assert 1 + 2 * d + 2 * dim - 2 * (d + 1) == 2 * dim - 1
        assert 1 + d + (d - 2) + 2 + 2 * dim - 2 * (d + 1) == 2 * dim - 1
    return f"{n1} dilation identities, {n2} exact ranks of the 1-jet map, dimensions of P_N"


def part3():
    """Lemma 2.5: the Laplacian on the complex sphere"""
    R = random.Random(3)
    n1 = n2 = 0
    for _ in range(25):
        D = R.randint(2, 5)
        f = frame(R, D, cplx=True)
        s, fs = f[0], f[1:]
        P = rand_poly(R, D, 4, 5)
        lhs = lap_sphere(P, s, D)
        g = grad(P, s, s, D)
        rhs = sum((hess(P, s, a, a, D) - g for a in fs), G(0))
        assert lhs == rhs
        n1 += 1
        # (c.s)^l with a null vector c is harmonic and homogeneous
        c = add(f[0], scale(I, f[1]))
        assert dot(c, c) == 0
        t = frame(R, D, cplx=True)[0]
        for l in range(0, 5):
            v = dot(c, t)
            # d^2/dt^2 along c vanishes; use E and the flat Laplacian directly
            flat = l * (l - 1) * dot(c, c) * (v ** (l - 2) if l >= 2 else G(0))
            val = flat - l * l * v ** l - (D - 2) * l * v ** l
            assert val == -l * (l + D - 2) * v ** l
            n2 += 1
    return f"{n1} polynomials with complex orthonormal frames, {n2} eigenvalues"


# second order jets in several variables: dict {(): c, (i,): c, (i,j) i<=j: c}, meaning sum c * product of variables
def jmul(a, b):
    r = {}
    for k, x in a.items():
        for l, y in b.items():
            if len(k) + len(l) <= 2:
                m = tuple(sorted(k + l))
                r[m] = r.get(m, G(0)) + x * y
    return r


def jadd(*js):
    r = {}
    for j in js:
        for k, x in j.items():
            r[k] = r.get(k, G(0)) + x
    return r


def jscale(c, a):
    return {k: cx(c) * x for k, x in a.items()}


def jpoly(P, S):
    r = {}
    for e, c in P.items():
        t = {(): c}
        for x, k in zip(S, e):
            for _ in range(k):
                t = jmul(t, x)
        r = jadd(r, t)
    return r


def lorentz(a, b):
    return dot(a[1:], b[1:]) - cx(a[0]) * b[0]


def iota(v):
    return [-I * cx(v[0])] + [cx(x) for x in v[1:]]


def future_frame(R, D):
    """rational frame of R^{1,D-1}: e_0 timelike and future directed, sigma with <sigma, sigma> = 1, the other vectors"""
    fr = frame(R, D, metric=[-1] + [1] * (D - 1))
    e0, sig, es = fr[0], fr[1], fr[2:]
    return (scale(-1, e0) if e0[0].re < 0 else e0), sig, es


def part4():
    """Lemma 3.4 (c): the Laplacian in the stereographic chart at sigma, at null vectors v"""
    R = random.Random(4)
    n = 0
    for _ in range(120):
        D = R.randint(2, 6)
        e0, sig, es = future_frame(R, D)
        T = [e0] + es
        v = [G(0)] * (D - 1)
        if D >= 3:
            c = rg(R, 5, 3)
            v = [c] + scale(c, frame(R, D - 2)[0] if D > 3 else [G(R.choice([-1, 1]))])
        assert lorentz(v, v) == 0
        N = R.randint(4, 6)
        P = rand_poly(R, D, 4, 5)
        # jets in t of kappa = <v+t, v+t>/4 and of X(v+t) = (1 + kappa, iota((1 - kappa) sigma + v + t))
        kap = {}
        for a in range(D - 1):
            sg = -1 if a == 0 else 1
            kap[(a,)] = v[a] * Fr(sg, 2)
            kap[(a, a)] = G(Fr(sg, 4))
        S = [jadd({(): G(1)}, kap)]
        isig, iT = iota(sig), [iota(t) for t in T]
        for k in range(D):
            t = {(): isig[k] + sum((v[a] * iT[a][k] for a in range(D - 1)), G(0))}
            for a in range(D - 1):
                t[(a,)] = iT[a][k]
            S.append(jadd(t, jscale(-isig[k], kap)))
        J = jpoly({(N - sum(e),) + tuple(e): c for e, c in P.items()}, S)
        c = lambda *k: J.get(tuple(k), G(0))
        s = [S[k + 1].get((), G(0)) for k in range(D)]
        assert dot(s, s) == 1
        box = sum((2 * c(a, a) * (-1 if a == 0 else 1) for a in range(D - 1)), G(0))
        rad = sum((v[a] * c(a) for a in range(D - 1)), G(0))
        # in general  box g = Delta P + (2N + D - 3)/2 dg[v] + N (D - 1)/2 g ;  the last two terms vanish in Lemma 3.4 (c)
        assert box == lap_sphere(P, s, D) + rad * Fr(2 * N + D - 3, 2) + c() * Fr(N * (D - 1), 2)
        n += 1
    return f"{n} exact second-order jets"


def part5():
    """Lemma 3.4 (a), (b): the chart maps the flat tube into the tube, and every boundary point is sigma + i y"""
    R = random.Random(5)
    n1 = n2 = 0
    while n1 < 400:
        D = R.randint(2, 6)
        e0, sig, es = future_frame(R, D)
        y = [G(abs(rq(R, 9, 3)))] + [G(rq(R, 9, 4)) for _ in es]
        if lorentz(y, y).re >= 0:
            continue
        x = [G(rq(R, 9, 3)) for _ in range(D - 1)]
        v = [a + I * b for a, b in zip(x, y)]
        k = lorentz(v, v) / 4
        X0 = 1 + k
        X = iota(add(scale(1 - k, sig), *[scale(a, t) for a, t in zip(v, [e0] + es)]))
        assert dot(X, X) == X0 * X0 and X0
        herm = X0.abs2() + X[0].abs2() - sum(c.abs2() for c in X[1:])
        assert herm == -2 * lorentz(y, y).re
        assert in_omega(scale(1 / X0, X))
        n1 += 1
    for _ in range(300):
        D = R.randint(3, 6)
        e0, sig, es = future_frame(R, D)
        c = Fr(R.randint(0, 9), 4)
        s = iota(add(sig, scale(I * c, add(e0, es[0]))))
        r, gap = omega_gap(s)
        assert dot(s, s) == 1 and r >= 0 and gap == 0
        n2 += 1
    return f"{n1} points of flat tubes, {n2} boundary points"


def lap_product(fac, s, D):
    """P = prod (c0 + c.s): returns (list of factor values, gradient functional, Delta_S P) at s"""
    val = [cx(c0) + dot(c, s) for c0, c in fac]

    def rest(*ex):
        r = G(1)
        for k, v in enumerate(val):
            if k not in ex:
                r = r * v
        return r
    m = len(fac)
    flat = G(0)
    dss = G(0)
    es = [dot(c, s) for _, c in fac]
    for i in range(m):
        for j in range(i + 1, m):
            p = rest(i, j)
            flat = flat + 2 * p * dot(fac[i][1], fac[j][1])
            dss = dss + 2 * p * es[i] * es[j]
    e = sum((rest(i) * es[i] for i in range(m)), G(0))
    lap = flat - (dss + e) - (D - 2) * e
    deriv = lambda v: sum((rest(i) * dot(fac[i][1], v) for i in range(m)), G(0))
    return val, deriv, lap


def part6():
    """Lemma 3.5: Im(box g / d_0 g) >= 0 at boundary zeros of exact products without zeros in the tube"""
    R = random.Random(6)
    count = [0, 0]
    for k in range(600):
        null = k % 2
        D = R.randint(3 if null else 2, 6)
        e0, sig, es = future_frame(R, D)
        if null:
            n = add(e0, es[0])
            s = iota(add(sig, scale(I * Fr(R.randint(1, 20), 7), n)))
            sp = iota(add(scale(-1, sig), scale(G(rq(R, 6, 3), Fr(R.randint(1, 20), 7)), n)))
            assert dot(s, sp) == -1                          # 1 + s.sp = 0, both on the boundary of the tube
            fac = [(1, sp)]
        else:
            s, fac = iota(sig), [(0, iota(add(e0, scale(Fr(R.randint(0, 5), 5), es[0])) if es else e0))]
        for _ in range(R.randint(0, 3)):
            fac.append((1, scale(Fr(R.randint(1, 10), 10), rand_dom(R, D))))
        if R.random() < .5:
            fac.append((1, scale(G(Fr(R.randint(1, 9), 3), rq(R, 5, 3)), [G(1)] + [G(0)] * (D - 1))))
        val, der, lap = lap_product(fac, s, D)
        assert val[0] == 0 and all(val[1:])
        A = der(iota(e0))
        assert A and (lap / A).im >= 0
        count[null] += 1
    return f"{count[1]} boundary zeros with y != 0, {count[0]} with y = 0, all signs as proved"


# ------------------------------------------------------------------------------------------------------
# Theorem 3.1 on zonal polynomials, exact Schur-Cohn test
# ------------------------------------------------------------------------------------------------------
def zero_free_disc(p):
    """True iff the polynomial p (low degree first, Gaussian rationals) has no zeros in |Q| <= 1"""
    p = list(p)
    while len(p) > 1:
        a0, an = p[0], p[-1]
        if a0.abs2() <= an.abs2():
            return False
        rev = [x.conj() for x in reversed(p)]
        p = [a0.conj() * x - an * y for x, y in zip(p, rev)][:-1]
        lead = p[0].re
        p = [G(x.re / lead, x.im / lead) for x in p]
    return bool(p[0])


def zonal_to_Q(P, N):
    """(1+Q)^N P((1-Q)/(1+Q)) for P = sum P_k u^k"""
    out = [G(0)] * (N + 1)
    for k, c in enumerate(P):
        if not c:
            continue
        a = [(-1) ** i * comb(k, i) for i in range(k + 1)]
        b = [comb(N - k, i) for i in range(N - k + 1)]
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] = out[i + j] + c * (x * y)
    return out


def zonal_heat(P, D, x):
    """e^{t Delta} on polynomials in u = s_1, with x = e^{-t} rational"""
    P = [cx(c) for c in P]
    out = [G(0)] * len(P)
    for l in range(len(P) - 1, -1, -1):
        c = P[l]
        if not c:
            continue
        # zonal eigenfunction u^l + ...: Delta u^k = k(k-1)u^{k-2} - k(k+D-2)u^k
        Y = {l: Fr(1)}
        lam = l * (l + D - 2)
        k = l
        while k >= 2:
            Y[k - 2] = Y[k] * k * (k - 1) / ((k - 2) * (k + D - 4) - lam)
            k -= 2
        for k, y in Y.items():
            P[k] = P[k] - c * y
            out[k] = out[k] + c * y * Fr(x) ** lam
    assert not any(P)
    return out


def part7():
    """Theorem 3.1 on zonal polynomials: exact zero-free test before and after the heat flow"""
    R = random.Random(7)
    n = back = nb_ = 0
    for _ in range(400):
        D = R.choice([2, 3, 4, 5, 6, 8, 11])
        N = R.randint(1, 5)
        P = [G(1)]
        for _ in range(N):                                   # zeros r of P(u) with Re r < 0
            r = G(-Fr(R.randint(1, 30), R.choice([10, 100])), rq(R, 6, 4))
            new = [G(0)] * (len(P) + 1)
            for i, c in enumerate(P):
                new[i + 1] = new[i + 1] + c
                new[i] = new[i] - r * c
            P = new
        assert zero_free_disc(zonal_to_Q(P, N))
        for x in (Fr(99, 100), Fr(9, 10), Fr(1, 2)):
            assert zero_free_disc(zonal_to_Q(zonal_heat(P, D, x), N))
            n += 1
        nb_ += 1
        back += not zero_free_disc(zonal_to_Q(zonal_heat(P, D, Fr(11, 10)), N))
    assert back > 0
    return f"{n} evolved polynomials zero-free; control: the backward flow creates zeros in {back} of {nb_} cases"


# ------------------------------------------------------------------------------------------------------
# Corollary 5.2: exact partition polynomials and Sturm certificates
# ------------------------------------------------------------------------------------------------------
def pairings(n):
    k = len(n)
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    out = []

    def rec(p, rem, cur):
        if p == len(pairs):
            if all(r % 2 == 0 for r in rem):
                out.append((tuple(r // 2 for r in rem), tuple(cur)))
            return
        i, j = pairs[p]
        for v in range(min(rem[i], rem[j]) + 1):
            r2 = list(rem)
            r2[i] -= v
            r2[j] -= v
            rec(p + 1, r2, cur + [v])
    rec(0, list(n), [])
    return out


@lru_cache(maxsize=None)
def moments(n, D):
    """mean over s in S^{D-1} of prod_i (v_i.s)^{n_i}, as a tuple of (coef, a, b) which stands for
    coef * prod_i (v_i.v_i)^{a_i} * prod_{i<j} (v_i.v_j)^{b_ij}"""
    tot = sum(n)
    if tot % 2:
        return ()
    den = 1
    for i in range(tot // 2):
        den *= D + 2 * i
    num = 1
    for a in n:
        num *= factorial(a)
    res = []
    for dg, off in pairings(n):
        d = 1
        for a in dg:
            d *= factorial(a) * 2 ** a
        for a in off:
            d *= factorial(a)
        res.append((Fr(num, d * den), dg, off))
    return tuple(res)


def partition_poly(n, edges, fields, D):
    """coefficients in z of the integral of prod (1+eps s_i.s_j)^m prod (1+z c s_{i,1})^k.
    edges {(i,j): (eps, m)}, fields [(c, k), ...]; vertex 0 stands for e_1."""
    fac = {(0, i): [Fr(comb(k, a)) * Fr(c) ** a for a in range(k + 1)] for i, (c, k) in enumerate(fields, 1)}
    for (i, j), (e, m) in edges.items():
        fac[(min(i, j), max(i, j))] = [Fr(comb(m, a)) * Fr(e) ** a for a in range(m + 1)]
    cur = {(0, ()): Fr(1)}
    for x in range(n, 0, -1):
        for pr, co in fac.items():
            if pr[1] != x:
                continue
            new = {}
            for (ze, mon), c in cur.items():
                dm = dict(mon)
                b = dm.get(pr, 0)
                for a, ca in enumerate(co):
                    if ca:
                        d2 = dict(dm)
                        if a + b:
                            d2[pr] = a + b
                        key = (ze + (a if pr[0] == 0 else 0), tuple(sorted(d2.items())))
                        new[key] = new.get(key, 0) + c * ca
            cur = new
        new = {}
        for (ze, mon), c in cur.items():
            mine = [(pr, e) for pr, e in mon if x in pr]
            rest = {pr: e for pr, e in mon if x not in pr}
            vs = [pr[0] for pr, e in mine]
            prs = [(i, j) for i in range(len(vs)) for j in range(i + 1, len(vs))]
            for co, _, off in (moments(tuple(e for pr, e in mine), D) if mine else ((Fr(1), (), ()),)):
                r = dict(rest)
                for (i, j), e in zip(prs, off):
                    if e:
                        p = (min(vs[i], vs[j]), max(vs[i], vs[j]))
                        r[p] = r.get(p, 0) + e
                key = (ze, tuple(sorted(r.items())))
                new[key] = new.get(key, 0) + c * co
        cur = new
    out = [Fr(0)] * (max(k[0] for k in cur) + 1)
    for (ze, mon), c in cur.items():
        assert not mon
        out[ze] += c
    return trim(out)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def pdivmod(a, b):
    a = list(a)
    q = [Fr(0)] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        f = a[-1] / b[-1]
        k = len(a) - len(b)
        q[k] = f
        for i, x in enumerate(b):
            a[i + k] -= f * x
        a.pop()
        while a and a[-1] == 0:
            a.pop()
    return q, a


def derivative(p):
    return [i * c for i, c in enumerate(p)][1:]


def poly_gcd(a, b):
    while b:
        a, b = b, pdivmod(a, b)[1]
        if b:
            b = [x / abs(b[-1]) for x in b]
    return a


def negative_roots(p):
    """(number of distinct roots in (-oo, 0], number of distinct complex roots) by a Sturm sequence"""
    g = poly_gcd(p, derivative(p))
    sf = trim(pdivmod(p, g)[0])
    seq = [sf, derivative(sf)]
    while True:
        r = pdivmod(seq[-2], seq[-1])[1]
        if not r:
            break
        seq.append([-x / abs(r[-1]) for x in r])

    def var(v):
        v = [x for x in v if x]
        return sum(1 for a, b in zip(v, v[1:]) if (a > 0) != (b > 0))
    return var([q[-1] * (-1) ** (len(q) - 1) for q in seq]) - var([q[0] for q in seq]), len(sf) - 1


def imaginary_zeros(n, edges, fields, D):
    """True if all zeros in z are purely imaginary, False if not, None if the polynomial is constant"""
    p = partition_poly(n, edges, fields, D)
    if len(p) <= 1:
        return None
    assert all(c == 0 for c in p[1::2])                      # even in z
    A = trim(p[0::2])
    if A[0] == 0:
        return False
    a, b = negative_roots(A)
    return a == b


def complete(n, e, m):
    return {(i, j): (e, m) for i in range(1, n + 1) for j in range(i + 1, n + 1)}


def cycle(n, e, m):
    return {(min(i, i % n + 1), max(i, i % n + 1)): (e, m) for i in range(1, n + 1)}


def part8():
    """Corollary 5.2 on a fixed list of graphs, D = 2,3,4,5,7,12,50; the integration routines against each other"""
    cases = [(2, {(1, 2): (1, 3)}, [(1, 3)] * 2),
             (3, complete(3, 1, 2), [(1, 2)] * 3),
             (3, complete(3, 1, 4), [(1, 4)] * 3),
             (3, complete(3, Fr(1, 2), 3), [(1, 2), (3, 3), (Fr(1, 5), 2)]),
             (4, cycle(4, 1, 3), [(1, 2)] * 4),
             (4, complete(4, 1, 1), [(1, 2)] * 4),
             (4, {(1, 2): (1, 4), (1, 3): (1, 4), (1, 4): (1, 4)}, [(0, 0), (1, 3), (1, 3), (1, 3)])]
    n = 0
    for D in (2, 3, 4, 5, 7, 12, 50):
        for c in cases:
            assert imaginary_zeros(*c, D) is True
            n += 1
    # independent check of the integration routine: moments of coordinates of a uniform point on the sphere
    R = random.Random(8)
    m = 0
    for _ in range(200):
        D = R.randint(2, 6)
        k = R.randint(1, 3)
        exps = tuple(R.randint(1, 4) for _ in range(k))
        vs = [[Fr(R.randint(-3, 3)) for _ in range(D)] for _ in range(k)]
        # brute force: expand prod (v_i.s)^{n_i} in monomials and use E s^a = prod (a_i-1)!! / (D(D+2)...)
        poly = {(0,) * D: Fr(1)}
        for v, e in zip(vs, exps):
            for _ in range(e):
                new = {}
                for mon, c in poly.items():
                    for i in range(D):
                        if v[i]:
                            mm = mon[:i] + (mon[i] + 1,) + mon[i + 1:]
                            new[mm] = new.get(mm, 0) + c * v[i]
                poly = new
        tot = Fr(0)
        for mon, c in poly.items():
            if all(a % 2 == 0 for a in mon):
                num, den = 1, 1
                for a in mon:
                    for j in range(1, a, 2):
                        num *= j
                for j in range(0, sum(mon), 2):
                    den *= D + j
                tot += c * Fr(num, den)
        prs = [(i, j) for i in range(k) for j in range(i + 1, k)]
        s2 = Fr(0)
        for t, dg, off in moments(exps, D):                  # the routine used by partition_poly
            for i, a in enumerate(dg):
                t = t * sum(x * x for x in vs[i]) ** a
            for (i, j), a in zip(prs, off):
                t = t * sum(x * y for x, y in zip(vs[i], vs[j])) ** a
            s2 += t
        assert s2 == tot
        m += 1
    # the two integration routines (Gram variables, explicit coordinates) give the same polynomial
    r = 0
    for _ in range(30):
        D, k = R.choice([(2, 3), (3, 3), (4, 2), (5, 2)])
        E, F, ed, fi = {}, [], [], []
        e1 = [G(1)] + [G(0)] * (D - 1)
        for i in range(k):
            c, q = Fr(R.randint(1, 8), 3), R.randint(1, 2)
            F.append((c, q))
            fi += [(i, 0, c, e1)] * q
            for j in range(i + 1, k):
                e, q = Fr(R.randint(1, 5), 5), R.randint(1, 2)
                E[(i + 1, j + 1)] = (e, q)
                ed += [(i, j, [[e * int(a == b) for b in range(D)] for a in range(D)])] * q
        assert [G(c) for c in partition_poly(k, E, F, D)] == general_poly(R, D, k, ed, fi)
        r += 1
    return f"{n} Sturm certificates, {m} sphere moments and {r} partition polynomials computed in two ways"


def sweep(seed, count):
    R = random.Random(seed)
    n = mx = 0
    while n < count:
        D = R.choice([2, 3, 4, 4, 5, 5, 6, 8, 11, 30])
        k = R.choice([2, 2, 3, 3, 3, 4, 4, 5])
        bud = {2: 12, 3: 6, 4: 3, 5: 2}[k]
        E = {}
        for i in range(1, k + 1):
            for j in range(i + 1, k + 1):
                if R.random() < .8:
                    eps = R.choice([Fr(1), Fr(1), Fr(1), Fr(R.randint(1, 9), 10)])
                    E[(i, j)] = (eps, R.randint(1, bud if k < 4 else R.choice([1, 1, bud])))
        F = [(R.choice([Fr(1), Fr(1), Fr(R.randint(0, 30), 10)]), R.randint(1, min(bud, 6))) for _ in range(k)]
        r = imaginary_zeros(k, E, F, D)
        if r is None:
            continue
        assert r is True, (D, k, E, F)
        n += 1
        mx = max(mx, sum(b for a, b in F if a))
    return n, mx


def part9():
    """Corollary 5.2 on random weighted graphs with 2 to 5 sites (first half)"""
    n, mx = sweep(901, 2500)
    return f"{n} random instances certified, degree in z up to {mx}"


def part10():
    """Corollary 5.2 on random weighted graphs with 2 to 5 sites (second half)"""
    n, mx = sweep(902, 2500)
    return f"{n} random instances certified, degree in z up to {mx}"


def part11():
    """Controls: the certificate detects violations; the antiferromagnetic example of Remark 7.3"""
    assert imaginary_zeros(3, complete(3, Fr(-1, 2), 2), [(1, 1)] * 3, 4) is False
    bad = 0
    for D in (2, 3, 4, 5, 6, 9):
        bad += imaginary_zeros(3, complete(3, -1, 3), [(1, 3)] * 3, D) is False
    assert bad == 6
    assert imaginary_zeros(3, complete(3, 6, 1), [(1, 3)] * 3, 4) is False
    p = partition_poly(3, complete(3, Fr(-1, 2), 2), [(1, 1)] * 3, 4)
    return "antiferromagnetic triangles fail for D = 2,3,4,5,6,9 and so does a factor with eps = 6; example: " \
           + " + ".join(f"({c}) z^{k}" for k, c in enumerate(p) if c)


def part12():
    """Remark 7.1: for D = 3 the Lie ball is a bidisc and the mean is Grace's contraction"""
    R = random.Random(12)
    n = 0
    for _ in range(300):
        q = [rg(R), rg(R)]
        u, v = q[0] + I * q[1], q[0] - I * q[1]
        Q = dot(q, q)
        assert Q == u * v
        q2 = q[0].abs2() + q[1].abs2()
        assert q2 == (u.abs2() + v.abs2()) / 2
        assert q2 ** 2 - Q.abs2() == ((u.abs2() - v.abs2()) / 2) ** 2     # so L^2 = max(|u|^2, |v|^2)
        n += 1
    m = 0
    for N in range(0, 6):
        # monomials X0^a X1^b (X2 + i X3)^c (X2 - i X3)^e of degree N, in terms of u, v; mean from sphere moments
        for a, b, c, e in cartesian(range(N + 1), repeat=4):
            if a + b + c + e != N:
                continue
            p = {}
            for i in range(a + 1):
                for j in range(b + 1):
                    k = i + j
                    key = (k + c, k + e)
                    p[key] = p.get(key, 0) + comb(a, i) * comb(b, j) * (-1) ** j * 2 ** (c + e)
            contr = sum((Fr(x, comb(N, i)) for (i, j), x in p.items() if i == j), Fr(0)) / (N + 1)
            # mean of s1^b (s2 + i s3)^c (s2 - i s3)^e over S^2
            mean = Fr(0)
            if c == e and b % 2 == 0:
                # E s1^b (1-s1^2)^c, s1 uniform on [-1,1]
                mean = sum(Fr((-1) ** i * comb(c, i), b + 2 * i + 1) for i in range(c + 1))
            assert contr == mean
            m += 1
        # these monomials span all u^i v^j with i, j <= N
        span = {}
        for i in range(N + 1):
            for j in range(N + 1):
                span[(i, j)] = len(span)
        rows = []
        for a, b, c, e in cartesian(range(N + 1), repeat=4):
            if a + b + c + e == N:
                row = [0] * len(span)
                for i in range(a + 1):
                    for j in range(b + 1):
                        row[span[(i + j + c, i + j + e)]] += comb(a, i) * comb(b, j) * (-1) ** j * 2 ** (c + e)
                rows.append(row)
        if N <= 4:
            assert rank(rows) == (N + 1) ** 2
    return f"{n} points, {m} monomials with contraction = mean, span of dimension (N+1)^2 for N <= 4"


def part13():
    """Remark 7.2: exp(J d.d') applied to (1+h.h)(1+h'.h') and its discriminant"""
    n = 0
    for D in range(2, 8):
        for J in (Fr(1, 3), Fr(1), Fr(5, 2), Fr(7)):
            # polynomial in h_1..h_D, h'_1..h'_D
            f = {(0,) * D: Fr(1)}
            for i in range(D):
                f[tuple(2 * int(k == i) for k in range(D))] = Fr(1)
            F = {a + b: x * y for a, x in f.items() for b, y in f.items()}
            tot = dict(F)
            cur = F
            for r in range(1, 5):
                new = {}
                for e, c in cur.items():
                    for i in range(D):
                        if e[i] and e[D + i]:
                            g = list(e)
                            g[i] -= 1
                            g[D + i] -= 1
                            new[tuple(g)] = new.get(tuple(g), 0) + c * e[i] * e[D + i]
                cur = {e: c * J / r for e, c in new.items()}
                for e, c in cur.items():
                    tot[e] = tot.get(e, 0) + c
            co = [Fr(0)] * 5
            for e, c in tot.items():
                if all(x == 0 for k, x in enumerate(e) if k not in (0, D)):
                    co[e[0] + e[D]] += c
            assert co == [1 + 2 * D * J * J, 0, 2 + 4 * J, 0, 1]
            disc = co[2] ** 2 - 4 * co[0]
            assert disc == 8 * J * (2 - (D - 2) * J)
            if D > 2:
                assert (disc < 0) == (J > Fr(2, D - 2))
            else:
                assert disc > 0
            n += 1
    return f"{n} pairs (D, J)"


def part14():
    """Section 6.3: the function Phi and the constants of the block-spin limit"""
    n = 0
    for D in range(2, 40):
        def poch(a, k):
            r = Fr(1)
            for i in range(k):
                r *= a + i
            return r
        ph = [1 / (Fr(4) ** k * factorial(k) * poch(Fr(D, 2), k)) for k in range(8)]     # coefficients of t^{2k}
        for k in range(8):                                   # E s_1^{2k} / (2k)!
            m = Fr(1)
            for j in range(k):
                m *= Fr(2 * j + 1, D + 2 * j)
            assert ph[k] == m / factorial(2 * k)
            if k >= 2:
                assert poch(Fr(D, 2), k) > Fr(D, 2) ** k
        # log Phi = t^2/(2D) - t^4/(4 D^2 (D+2)) + ...
        assert ph[1] == Fr(1, 2 * D)
        assert ph[2] - ph[1] ** 2 / 2 == -Fr(1, 4 * D * D * (D + 2))
        # eta = D phi:  D^4/(4 D^2 (D+2)) = D^2/(4(D+2)),  (D beta/D^2) D^2/2 = D beta/2
        assert Fr(D ** 4, 4 * D * D * (D + 2)) == Fr(D * D, 4 * (D + 2))
        n += 1
    return f"{n} values of D"


def part15():
    """Section 1.2: Psi(1,1,-6) > 0 > Psi(1,1,-8) for two plane rotors with J = 1, with a rigorous error bound"""
    # Psi(z1.z1, z2.z2, z1.z2) = mean over t of e^{cos t} I_0(sqrt(X)), X = 2 + 2 w cos t + 2 r sin t, r^2 = 1 - w^2
    K, M = 40, 40

    def mom(a, b):                                           # mean of cos^a t sin^b t
        if a % 2 or b % 2:
            return Fr(0)
        num = den = 1
        for j in range(1, a, 2):
            num *= j
        for j in range(1, b, 2):
            num *= j
        for j in range(2, a + b + 1, 2):
            den *= j
        return Fr(num, den)
    inv = [Fr(1, factorial(m)) for m in range(M + 1)]

    @lru_cache(maxsize=None)
    def em(a, b):                                            # mean of e^{cos t} cos^a t sin^b t, exponential cut at M
        return sum(inv[m] * mom(a + m, b) for m in range(M + 1))
    res = {}
    for w in (-6, -8):
        tot = Fr(0)
        for k in range(K + 1):
            t = Fr(0)
            for l in range(0, k + 1, 2):
                for j in range(k - l + 1):
                    i = k - l - j
                    c = Fr(factorial(k), factorial(i) * factorial(j) * factorial(l))
                    t += c * 2 ** i * Fr(2 * w) ** j * Fr(4 * (1 - w * w)) ** (l // 2) * em(j, l)
            tot += t / (Fr(4) ** k * factorial(k) ** 2)
        # |X| <= (|z1|+|z2|)^2 = 4|w|; cut of the Bessel series and of the exponential series
        B = Fr(abs(w))
        err = 3 * 2 * B ** (K + 1) / Fr(factorial(K + 1)) ** 2
        err += 2 * inv[M] * sum(B ** k / Fr(factorial(k)) ** 2 for k in range(K + 1))
        res[w] = (tot, err)
    a, ea = res[-6]
    b, eb = res[-8]
    assert a - ea > 0 and b + eb < 0
    return f"Psi(1,1,-6) = {float(a):.6f}, Psi(1,1,-8) = {float(b):.6f}, error below {float(max(ea, eb)):.1e}"


def expand(D, n, edges, fields, keep=0):
    """prod (1 + eps s_x . R s_y) prod (1 + (i alpha + z beta) g . s_x), integrated over the sites keep, ..., n-1.
    edges [(x, y, matrix eps R)], fields [(x, alpha, beta, g)], sites 0..n-1; explicit coordinates, no Gram trick.
    Returns (pre, poly): poly = {exponents: (a, b)} with integers a, b stands for the polynomial with the coefficients
    pre * (a + b i), pre > 0 rational, in the remaining coordinates; last slot of the exponents: power of z"""
    zero = (0,) * (n * D + 1)
    pre = Fr(1)

    def times(cur, fac):
        nonlocal pre
        den = lcm(*(q.denominator for _, c in fac for q in (c.re, c.im)))
        pre /= den
        fac = [(f, int(c.re * den), int(c.im * den)) for f, c in fac]
        new = {}
        for e, (a, b) in cur.items():
            for f, c, d in fac:
                k = tuple(map(plus, e, f))
                u, v = new.get(k, (0, 0))
                new[k] = (u + a * c - b * d, v + a * d + b * c)
        return new

    def unit(*idx):
        e = list(zero)
        for i in idx:
            e[i] += 1
        return tuple(e)
    cur = {zero: (1, 0)}
    for x in range(n - 1, -1, -1):
        for a, b, M in edges:
            if max(a, b) == x:
                cur = times(cur, [(zero, G(1))] + [(unit(a * D + i, b * D + j), cx(M[i][j]))
                                                   for i in range(D) for j in range(D) if M[i][j]])
        for y, al, be, g in fields:
            if y == x:
                fac = [(zero, G(1))]
                for i in range(D):
                    if g[i]:
                        if al:
                            fac.append((unit(x * D + i), I * al * g[i]))
                        if be:
                            fac.append((unit(x * D + i, n * D), be * g[i]))
                cur = times(cur, fac)
        if x < keep:
            continue
        top = max(sum(e[x * D:(x + 1) * D]) for e in cur)    # common denominator D (D+2) ... (D+top-2)
        top += top % 2
        for j in range(0, top, 2):
            pre /= D + j
        new = {}
        for e, (a, b) in cur.items():
            mon = e[x * D:(x + 1) * D]
            if any(m % 2 for m in mon):
                continue
            num = 1
            for m in mon:
                for j in range(1, m, 2):
                    num *= j
            for j in range(sum(mon), top, 2):
                num *= D + j
            k = e[:x * D] + (0,) * D + e[(x + 1) * D:]
            u, v = new.get(k, (0, 0))
            new[k] = (u + a * num, v + b * num)
        cur = new
    return pre, cur


def general_poly(R, D, n, edges, fields):
    """integral of the product in expand() over all sites, as a polynomial in z"""
    pre, cur = expand(D, n, edges, fields)
    out = [G(0)] * (max(e[-1] for e in cur) + 1)
    for e, (a, b) in cur.items():
        out[e[-1]] = out[e[-1]] + G(pre * a, pre * b)
    while out and not out[-1]:
        out.pop()
    return out


def right_half_plane_free(p, shift):
    """exact test: p has no zeros with Re z >= shift"""
    n = len(p) - 1
    q = [G(0)] * (n + 1)                                     # p(u + shift)
    for k, c in enumerate(p):
        for j in range(k + 1):
            q[j] = q[j] + c * comb(k, j) * shift ** (k - j)
    return zero_free_disc(zonal_to_Q(q, n))


def random_model(R, stretch=None):
    D = R.choice([2, 3, 3, 4])
    n = R.choice([2, 3])

    def rot():
        f = frame(R, D - 1) if D > 2 else [[G(R.choice([1, -1]))]]
        return [[G(1)] + [G(0)] * (D - 1)] + [[G(0)] + list(v) for v in f]
    edges = []
    for a in range(n):
        for b in range(a + 1, n):
            eps = R.choice([Fr(1), Fr(1), Fr(R.randint(1, 9), 10)])
            edges.append((a, b, [[eps * x for x in row] for row in rot()]))
    if n == 2:                                               # two different rotations on the same edge
        edges.append((0, 1, rot()))
    fields = []
    for x in range(n):
        for _ in range(2 if n == 2 else 1):
            v = [rq(R, 6, 3) for _ in range(D - 1)]
            vv = sum(y * y for y in v)
            top = Fr(1) if stretch is None else Fr(stretch)  # |v| <= 1 by the bound |v| <= (1 + |v|^2)/2
            if vv:
                v = [top * 2 * y / (1 + vv) for y in v]
            fields.append((x, rq(R, 9, 3), Fr(R.randint(1, 12), 4), [G(1)] + [I * y for y in v]))
    return D, n, edges, fields


def part16():
    """Theorem 5.1 with complex transverse fields and rotated couplings: no zeros in the open right half-plane"""
    R = random.Random(16)
    n = 0
    while n < 600:
        p = general_poly(R, *random_model(R))
        if len(p) < 2:
            continue
        assert right_half_plane_free(p, Fr(1, 1000))
        n += 1
    bad = tried = 0
    while tried < 100:                                       # control: g = (1, i v) with |v| up to 3 is not in K
        p = general_poly(R, *random_model(R, stretch=3))
        if len(p) < 2:
            continue
        bad += not right_half_plane_free(p, Fr(1, 1000))
        tried += 1
    assert bad > 0
    return f"{n} models with D <= 4, no zeros; control: with |v| up to 3 zeros appear in {bad} of {tried} models"


@lru_cache(maxsize=None)
def sphere_moment(mon):
    """mean of prod_i s_i^{a_i} over S^{D-1}, D = len(mon)"""
    if any(a % 2 for a in mon):
        return Fr(0)
    r = Fr(1)
    k = 0
    for a in mon:                                            # add the powers two at a time
        for j in range(1, a, 2):
            r *= Fr(j, len(mon) + k)
            k += 2
    return r


def by_parity(expansion, D):
    """the polynomial (at z = 1) in the coordinates of the sites 0 and 1, sorted by the parities of the exponents"""
    pre, cur = expansion
    out = {}
    for e, (a, b) in cur.items():
        m = e[:2 * D]
        grp = out.setdefault(tuple(k & 1 for k in m), {})
        u, v = grp.get(m, (0, 0))
        grp[m] = (u + a, v + b)
    return pre, out


def mean01(groups, D, *idx):
    """integral over the sites 0 and 1 of the polynomial times prod of the coordinates idx (other parities give 0)"""
    pre, out = groups
    odd = [0] * (2 * D)
    for i in idx:
        odd[i] ^= 1
    re = im = Fr(0)
    for e, (a, b) in out.get(tuple(odd), {}).items():
        m = list(e)
        for i in idx:
            m[i] += 1
        w = sphere_moment(tuple(m[:D])) * sphere_moment(tuple(m[D:]))
        re += a * w
        im += b * w
    return G(pre * re, pre * im)


def positive_semidefinite(S):
    def det(M):
        return M[0][0] if len(M) == 1 else sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]])
                                               for j in range(len(M)))
    k = len(S)
    return all(det([[S[a][b] for b in idx] for a in idx]) >= 0
               for m in range(1, 1 << k) for idx in [[a for a in range(k) if m >> a & 1]])


def in_closed_tube(M):
    return M[0].re >= 0 and M[0].re ** 2 >= sum(m.im ** 2 for m in M[1:])


def dominated(R, sign):
    """real fields orthogonal to e_1: G = <s_{0,1} s_{1,1}> >= 0 and G^2 - T^t T >= 0, T = <s_{0,perp}; s_{1,perp}>"""
    D, n, edges, _ = random_model(R)
    if sign < 0:
        edges = [(a, b, [[-x for x in row] for row in M]) for a, b, M in edges]
    fields = []
    for x in range(n):                                       # positive weight (1 + u f.s_perp / 2)^2 + u^2 s_1^2 / 4
        f, u = frame(R, D - 1)[0] if D > 2 else [G(1)], rq(R, 9, 3)
        fields += [(x, -u / 2, 0, [G(1)] + [I * y for y in f]), (x, u / 2, 0, [G(1)] + [-I * y for y in f])]
    cur = by_parity(expand(D, n, edges, fields, keep=2), D)
    Z = mean01(cur, D)
    assert Z.im == 0 and Z.re > 0
    a = [mean01(cur, D, i) / Z for i in range(D)]
    b = [mean01(cur, D, D + i) / Z for i in range(D)]
    C = [[mean01(cur, D, i, D + j) / Z - a[i] * b[j] for j in range(D)] for i in range(D)]
    assert all(x.im == 0 for row in C for x in row) and not a[0] and not b[0]
    assert not any(C[0][j] or C[j][0] for j in range(1, D))
    g = C[0][0].re
    T = [[C[i][j].re for j in range(1, D)] for i in range(1, D)]
    S = [[(g * g if i == j else 0) - sum(r[i] * r[j] for r in T) for j in range(D - 1)] for i in range(D - 1)]
    return g >= 0 and positive_semidefinite(S)


def part17():
    """Corollary 1.5(a), (b): the complex magnetization stays in the tube; transverse correlations dominate"""
    R = random.Random(17)

    def tube(stretch=None, twice=False):
        model = random_model(R, stretch)
        D = model[0]
        groups = by_parity(expand(*model, keep=2), D)
        Z = mean01(groups, D)
        assert Z or stretch
        if twice:                                            # the integration routines against each other
            assert Z == sum(general_poly(R, *model), G(0))
        return all(in_closed_tube([mean01(groups, D, D * x + i) / Z for i in range(D)]) for x in (0, 1))
    na, nb, nc = 300, 150, 100
    assert all(tube(twice=k % 5 == 0) for k in range(na))
    assert all(dominated(R, 1) for _ in range(nb))
    bad = sum(not tube(3) for _ in range(nc))                # controls: |v| up to 3 in g = (1, i v); negative couplings
    neg = sum(not dominated(R, -1) for _ in range(nc))
    assert bad > 0 and neg > 0
    return (f"{na} models with complex fields, {nb} with real fields; controls: violated in {bad} of {nc} models with "
            f"|v| up to 3, in {neg} of {nc} antiferromagnetic models")


PARTS = {i: globals()[f"part{i}"] for i in range(1, 18)}


def run(i):
    t = time.time()
    try:
        msg, ok = PARTS[i](), True
    except AssertionError as e:
        msg, ok = f"ASSERTION FAILED {e}", False
    return i, ok, msg, time.time() - t


def main():
    args = sys.argv[1:]
    jobs = 4
    if "-j" in args:
        k = args.index("-j")
        jobs = int(args[k + 1])
        del args[k:k + 2]
    todo = [int(a) for a in args] or sorted(PARTS)
    t = time.time()
    good = True
    if jobs > 1 and len(todo) > 1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=jobs) as ex:
            results = ex.map(run, todo)
            for i, ok, msg, dt in results:
                good &= ok
                print(f"[{'PASS' if ok else 'FAIL'}] {i:2d}. {PARTS[i].__doc__.strip()}\n        {msg}  ({dt:.1f}s)", flush=True)
    else:
        for i in todo:
            i, ok, msg, dt = run(i)
            good &= ok
            print(f"[{'PASS' if ok else 'FAIL'}] {i:2d}. {PARTS[i].__doc__.strip()}\n        {msg}  ({dt:.1f}s)", flush=True)
    print(f"{'ALL CHECKS PASSED' if good else 'SOME CHECK FAILED'} ({len(todo)} parts, {time.time() - t:.0f}s)")
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
