#!/usr/bin/env python3
"""Exact algebraic and rational-bound checks for paper.tex (Python 3.9+, stdlib only).

Run with `python3 -I check_torus_hoops.py`. No floating-point arithmetic, external
dependencies, data files, numerical geometry, or finite search over foliations.

Scope: this script verifies exact polynomial/Laurent-polynomial identities and
rational inequalities used in the paper (Hopf submersion, Berger frame curvature
and single-sphere torus bound, conformal scalar curvature, slice Ricci/scalar
formulas in dimensions 2, 3, 4 for both signatures, Moser collar identities, neck
and end mass derivatives, Schwarzschild-Tangherlini normalization, Cartesian ADM
flux, eigenvalues of P, contracted Bianchi cancellation div_q P = d(tr_q P), and
final rational bounds). Global topological, compactness, stability, outermostness,
and uniform time-strip arguments are proved analytically in the paper and are not
certified by this script.
"""
from fractions import Fraction as Q
from itertools import permutations, product


class P:
    """Sparse rational Laurent polynomials keyed by sorted tuples of (name, power)."""
    def __init__(self, c=0):
        if isinstance(c, dict):
            self.terms = {m: Q(v) for m, v in c.items() if v}
        elif isinstance(c, str):
            self.terms = {((c, 1),): Q(1)}
        elif isinstance(c, P):
            self.terms = dict(c.terms)
        else:
            self.terms = {(): Q(c)} if c else {}

    def __add__(self, b):
        d = dict(self.terms)
        for m, v in P(b).terms.items():
            d[m] = d.get(m, 0) + v
        return P(d)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -v for m, v in self.terms.items()})

    def __sub__(self, b):
        return self + (-P(b))

    def __rsub__(self, b):
        return P(b) - self

    def __mul__(self, b):
        d = {}
        for m, x in self.terms.items():
            for n, y in P(b).terms.items():
                e = dict(m)
                for t, v in n:
                    e[t] = e.get(t, 0) + v
                key = tuple(sorted((t, v) for t, v in e.items() if v))
                d[key] = d.get(key, 0) + x * y
        return P(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            if len(self.terms) != 1:
                raise ValueError("negative power of non-monomial")
            ((m, v),) = self.terms.items()
            return P({tuple((t, n * k) for t, k in m): v ** n})
        r = P(1)
        for _ in range(n):
            r = r * self
        return r

    def __truediv__(self, b):
        return self * P(b) ** (-1)

    def __rtruediv__(self, b):
        return P(b) * self ** (-1)

    def diff(self, name):
        out = P()
        for m, v in self.terms.items():
            k = dict(m).get(name, 0)
            if k:
                out += P({m: v * k}) / P(name)
        return out


checks = 0


def eq(a, b):
    global checks
    d = P(a) - b
    if d.terms:
        raise ArithmeticError(d.terms)
    checks += 1


def verify(statement):
    global checks
    if not statement:
        raise ArithmeticError("inequality failed")
    checks += 1


def norm2(v):
    return sum(u * u for u in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(A):
    n = len(A)
    ans = 0
    for p in permutations(range(n)):
        term = (-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        for i in range(n):
            term *= A[i][p[i]]
        ans += term
    return ans


def topology_and_hopf():
    # Rank-one pairing determinant when A1 = x C- and B2 = y C+.
    x, y, l = map(P, "xyl")
    eq(det([[l, y * l], [x * l, x * y * l]]), 0)
    # Hopf map norm and Riemannian submersion identity on S^3 subset C^2.
    a, b, c, d = z = list(map(P, "abcd"))
    v = list(map(P, "efgh"))
    hopf = [a * c + b * d, b * c - a * d, (a * a + b * b - c * c - d * d) / 2]
    dh = [dot([u.diff(i) for i in "abcd"], v) for u in hopf]
    vertical = [-b, a, -d, c]
    eq(4 * norm2(hopf), norm2(z) ** 2)
    eq(norm2(dh), norm2(z) * norm2(v) - dot(vertical, v) ** 2)
    t = P("t")
    eq(det([[1, 0, 0], [0, 1, 0], [0, 0, t * t]]), t * t)
    # Base hemisphere area / pi = 1/2, smooth lower bound 2a / pi = 1,
    # unit S^3 volume / pi^2 = 2, Berger volume / pi^2 = 2t.
    eq(4 * Q(1, 2) ** 2 * Q(1, 2), Q(1, 2))
    eq(2 * Q(1, 2), Q(1, 1))
    eq(4 * Q(1, 2) ** 2 * 2 * t, 2 * t)
    # Single Berger sphere latitude torus area^2 / (16 pi^4) = t^2 s (1-s) <= t^2 / 4.
    s = P("s")
    eq(Q(1, 4) - s * (1 - s), (s - Q(1, 2)) ** 2)
    # 5D Schwarzschild-Tangherlini Clifford-foliation coefficient: max torus area 2 pi^2 (2m),
    # energy E = 3 pi m / 4 -> max_s A(s) / E = 16 pi / 3.
    eq(Q(2 * 2, 1) / Q(3, 4), Q(16, 3))


def berger():
    # Right-invariant frame coefficients from quaternion multiplication.
    t = P("t")
    xyz = [[0, -1, 0], [0, 0, -1], [-1 / t, 0, 0]]
    ind = range(3)
    tri = list(product(ind, repeat=3))
    c = {}
    for i, j in product(ind, repeat=2):
        x, y = xyz[i], xyz[j]
        br = [-2 * (x[(k + 1) % 3] * y[(k + 2) % 3] - x[(k + 2) % 3] * y[(k + 1) % 3])
              for k in ind]
        for k in ind:
            c[i, j, k] = -br[(k + 1) % 3] * (t if k == 2 else 1)
    for k, target in enumerate([2 / t, 2 / t, 2 * t]):
        eq(c[(k + 1) % 3, (k + 2) % 3, k], target)
    G = {(i, j, k): Q(1, 2) * (c[i, j, k] - c[j, k, i] + c[k, i, j]) for i, j, k in tri}
    for i, j, k in tri:
        eq(G[i, j, k] + G[i, k, j], 0)
        eq(G[i, j, k] - G[j, i, k], c[i, j, k])
        if i == j:
            eq(G[i, j, k], 0)
    for i, target in enumerate([t, t, 2 / t - t]):
        eq(G[i, (i + 1) % 3, (i + 2) % 3], target)
    K = []
    for i in ind:
        j = (i + 1) % 3
        K.append(sum(G[j, j, m] * G[i, m, i] - G[i, j, m] * G[j, m, i]
                     - c[i, j, m] * G[m, j, i] for m in ind))
    for k, target in zip(K, [4 - 3 * t * t, t * t, t * t]):
        eq(k, target)
    eq(2 * sum(K), 8 - 2 * t * t)
    verify(8 - 2 * 1 ** 2 >= 6)


def conformal():
    # Contraction of Christoffel difference in orthonormal normal coordinates.
    I = range(3)
    u = list(map(P, "xyz"))
    H = [[P("q" + str(min(i, j)) + str(max(i, j))) for j in I] for i in I]

    def C(i, j, k, v):
        return (i == k) * v[j] + (j == k) * v[i] - (i == j) * v[k]

    derivative = sum(C(i, i, k, H[k]) - C(i, k, k, H[i]) for i, k in product(I, repeat=2))
    square = sum(C(k, m, k, u) * C(i, i, m, u) - C(i, m, k, u) * C(i, k, m, u)
                 for i, k, m in product(I, repeat=3))
    eq(derivative, -4 * sum(H[i][i] for i in I))
    eq(square, -2 * norm2(u))
    w, dw, lap = map(P, ["w", "dw2", "lap"])
    eq((6 - 4 * (2 * lap / w - 2 * dw / w ** 2) - 2 * 4 * dw / w ** 2) / w ** 4,
       (6 * w - 8 * lap) / w ** 5)
    # Pole conformal factor identity: cosh(x)/cosh(x - c) = (1 + e^{2x})/(e^c + e^{-c} e^{2x}).
    # Write E = e^x and C = e^c; then cosh(x) = (E + E^{-1})/2 and cosh(x-c) = (E/C + C/E)/2.
    E, C = map(P, ["E", "C"])
    eq((E + 1 / E) * (C + E ** 2 / C), (E / C + C / E) * (1 + E ** 2))
    # Stereographic metric with rho = 2 E: drho^2 / (1 + rho^2/4)^2 = 4 E^2 dx^2 / (1 + E^2)^2 = sech^2(x) dx^2.
    eq(4 * E ** 2 * ((E + 1 / E) / 2) ** 2, (1 + E ** 2) ** 2)


def slice_curvature():
    """Contract the metric two-jet directly for spatial dimensions 2, 3, 4 and both signs."""
    for n, sigma in product((2, 3, 4), (1, -1)):
        whole, space = range(n + 1), range(1, n + 1)
        signs = [sigma] + [1] * n

        def two(label, i, j):
            return P(f"{label}{min(i, j)}{max(i, j)}")

        def B(i, j):
            return two("B", i, j)

        def D(i, j):
            return two("D", i, j)

        def C(i, j, k):
            return two("C" + str(k), i, j)

        def dg(i, j, k):
            return 2 * B(i, j) if i * j and k == 0 else 0

        def ddg(i, j, k, l):
            if not i * j or k * l:
                return 0
            return 2 * (D(i, j) if k + l == 0 else C(i, j, k + l))

        def lower(a, b, c):
            return Q(1, 2) * (dg(a, b, c) + dg(a, c, b) - dg(b, c, a))

        def d_lower(a, b, c, k):
            return Q(1, 2) * (ddg(a, b, c, k) + ddg(a, c, b, k) - ddg(b, c, a, k))

        G = {(a, b, c): signs[a] * lower(a, b, c)
             for a, b, c in product(whole, repeat=3)}

        def derivative(a, b, c, k):
            return signs[a] * (d_lower(a, b, c, k) -
                               sum(dg(a, f, k) * G[f, b, c] for f in whole))

        Ric = {}
        for b, c in product(whole, repeat=2):
            Ric[b, c] = (sum(derivative(a, b, c, a) - derivative(a, b, a, c)
                             for a in whole)
                         + sum(G[a, a, f] * G[f, b, c] - G[a, c, f] * G[f, b, a]
                               for a, f in product(whole, repeat=2)))
        H = sum(B(i, i) for i in space)
        sq = sum(B(i, j) ** 2 for i, j in product(space, repeat=2))
        Hp = sum(D(i, i) for i in space) - 2 * sq
        eq(Ric[0, 0], -Hp - sq)
        for i in space:
            div = sum(C(i, j, j) - C(j, j, i) for j in space)
            eq(Ric[0, i], div)
            eq(Ric[i, 0], div)
            for j in space:
                eq(Ric[i, j], -sigma * (D(i, j) + H * B(i, j) -
                                        2 * sum(B(i, k) * B(k, j) for k in space)))
        eq(sum(signs[a] * Ric[a, a] for a in whole), -sigma * (2 * Hp + H ** 2 + sq))


def collar_and_neck():
    r, rp, rpp, L, r0, u, a0 = map(P, ["r", "rp", "rpp", "L", "r0", "u", "a0"])
    # Neck waist factorization r - (r^3 + a0 - a0^3) = (r - a0)(1 - r^2 - a0*r - a0^2).
    eq(r - (r ** 3 + a0 - a0 ** 3), (r - a0) * (1 - r ** 2 - a0 * r - a0 ** 2))
    # For a0 < b/4 < 1/16, waist denominator 1 - 3 a0^2 > 13/16.
    verify(1 - 3 * Q(1, 16) ** 2 > Q(13, 16))
    # Transition lower bound on [b/2, 3b/4]: 3r^2 - b^2/4 >= 2r^2 -> 2p'/r^2 >= 4.
    verify(3 * Q(1, 2) ** 2 - Q(1, 4) == 2 * Q(1, 2) ** 2)
    verify(3 * Q(1, 4) ** 2 < Q(1, 2))
    # Trace-free shape variation with two independent diagonal entries.
    a, b, c, d, e = map(P, "abcde")
    W = [[a, b, c], [b, d, e], [c, e, -a - d]]
    B = [[(i == j) * rp / r + W[i][j] / (2 * L) for j in range(3)] for i in range(3)]
    eq(sum(B[i][i] for i in range(3)), 3 * rp / r)
    eq(sum(map(norm2, B)), 3 * rp ** 2 / r ** 2 + sum(map(norm2, W)) / (4 * L ** 2))
    for n in (2, 3):
        H = n * rp / r
        Hp = n * (rpp / r - rp ** 2 / r ** 2)
        scalar = n * (n - 1) / r ** 2 - 2 * Hp - H ** 2 - n * rp ** 2 / r ** 2
        mass = r ** (n - 1) * (1 - rp ** 2)
        dm_dr = mass.diff("r") + mass.diff("rp") * rpp / rp
        eq(scalar, n * dm_dr / r ** n)
    radius = r0 * (1 + u ** 2 / (4 * L ** 2))
    eq(radius.diff("u") ** 2, r0 * (radius - r0) / L ** 2)
    eq(3 * radius.diff("u").diff("u") / r0, 3 / (2 * L ** 2))
    # m0'/r = 2 - (3r/r0 - 2)(r0/L)^2 on r/r0 in [5/4, 3/2], L >= 2 r0.
    verify(3 * Q(5, 4) - 2 > 0)
    verify(2 - (3 * Q(3, 2) - 2) / 4 == Q(11, 8))
    verify(Q(11, 8) > 0)
    verify(1 < 2 * Q(5, 4) ** 3)
    eq((-r0 ** 3 / r).diff("r"), r0 ** 3 / r ** 2)
    eq(3 * (r0 ** 3 / r ** 2) / r ** 3, 3 * r0 ** 3 / r ** 5)


def adm_and_spacetime():
    # Cartesian ADM flux: with n_i = x_i / r, dn_i/dx_j = (delta_ij - n_i n_j) / r.
    r, F, Fp = map(P, ["r", "F", "Fp"])
    n = [P("n" + str(i)) for i in range(4)]
    D = [[((i == j) - n[i] * n[j]) / r for j in range(4)] for i in range(4)]
    flux = sum((Fp * n[j] * n[i] * n[j] + F * (D[i][j] * n[j] + n[i] * D[j][j])
                - Fp * n[i] * n[j] * n[j] - 2 * F * n[j] * D[j][i]) * n[i]
               for i, j in product(range(4), repeat=2))
    eq(flux, 3 * F * norm2(n) / r)
    eq(Q(3 * 2, 16), Q(3, 8))
    # P and Einstein tensor at t = 0 for arbitrary symmetric Ricci in 4D.
    I = range(4)
    S = [[P("R" + str(min(i, j)) + str(max(i, j))) for j in I] for i in I]
    R = sum(S[i][i] for i in I)
    Pij = [[-S[i][j] + (i == j) * R / 6 for j in I] for i in I]
    tr = sum(Pij[i][i] for i in I)
    eq(tr, -R / 3)
    eq(-tr + (R + 2 * tr) / 2, R / 2)
    for i, j in product(I, repeat=2):
        eq(S[i][j] + Pij[i][j] - (i == j) * (R + 2 * tr) / 2, 0)
    # Contracted Bianchi cancellation: div_q P = -div_q Ric + (1/6) dR = (-1/2 + 1/6) dR = d(tr_q P).
    eq(-Q(1, 2) + Q(1, 6), -Q(1, 3))
    # Explicit radial/tangential eigenvalues of q^{-1} P on the end F = 1 - M/r^2 + b/r^3.
    M, b = map(P, ["M", "b"])
    F_end = 1 - M / r ** 2 + b / r ** 3
    K_rad = -F_end.diff("r") / (2 * r)
    K_tan = (1 - F_end) / r ** 2
    Ric_r = 3 * K_rad
    Ric_t = K_rad + 2 * K_tan
    R_end = Ric_r + 3 * Ric_t
    eq(R_end, 3 * b / r ** 5)
    pr = -Ric_r + R_end / 6
    pt = -Ric_t + R_end / 6
    eq(pr, 3 * M / r ** 4 - 4 * b / r ** 5)
    eq(pt, -M / r ** 4 + b / r ** 5)
    eq(pr + 3 * pt, -R_end / 3)
    # Radial divergence on end: d(pr)/dr + 3(pr - pt)/r == d(tr_q P)/dr.
    eq(pr.diff("r") + 3 * (pr - pt) / r, (-R_end / 3).diff("r"))


def bounds():
    # Volumes in units of pi^2, areas and energies in units of pi.
    eq(2 * 2 + 2 + 2, 8)
    mass_factor = Q(3, 2) ** 2 + Q(2, 3)
    eq(mass_factor, Q(35, 12))
    verify(mass_factor < 4)
    eq(Q(3, 8) * mass_factor, Q(35, 32))
    verify(Q(35, 32) < Q(3, 2))
    eps = Q(1, 2 ** 17)
    rmax = Q(1, 32)
    eq(rmax ** 3, 4 * eps)
    emax = Q(3, 8) * 4 * rmax ** 2
    eq(emax, Q(3, 2048))
    # Smooth foliation lower bound beta >= pi gives beta/E > 2048/3.
    eq(Q(1, 1) / emax, Q(2048, 3))
    # Continuous foliation lower bound beta_cont >= pi/2 gives beta_cont/E > 1024/3.
    eq(Q(1, 2) / emax, Q(1024, 3))
    # Both beat the printed larger coefficient 16 pi^2 / 3 (using pi < 4).
    verify(Q(2048, 3) > Q(1024, 3))
    verify(Q(1024, 3) > Q(16 * 4 ** 2, 3))


if __name__ == "__main__":
    for routine in (
        topology_and_hopf,
        berger,
        conformal,
        slice_curvature,
        collar_and_neck,
        adm_and_spacetime,
        bounds,
    ):
        routine()
        print("PASS", routine.__name__)
    print("All", checks, "exact algebra and inequality checks passed.")
