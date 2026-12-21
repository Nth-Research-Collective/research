#!/usr/bin/env python3
"""Exact rational and symbolic algebra checks for paper.tex.

Run: python3 -I -B check_horizon_bounds.py

Zero third-party dependencies (Python standard library only). Uses exact
rationals and multivariate polynomials over Q with dimensional parameters kept
symbolic. This verifies finite algebraic, combinatorial, and curvature
identities; analytic, topological, compactness, and uniform time-strip
arguments are proved in the manuscript text.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that assertions execute.")


class P:
    """Multivariate polynomial over Q. A monomial is a sorted tuple of names."""

    def __init__(self, x):
        if isinstance(x, P):
            self.d = x.d
        elif isinstance(x, str):
            self.d = {(x,): Q(1)}
        elif isinstance(x, dict):
            self.d = {m: a for m, a in x.items() if a}
        else:
            self.d = {(): Q(x)} if x else {}

    def __eq__(self, other):
        return self.d == P(other).d

    def __add__(self, other):
        d = Counter(self.d)
        d.update(P(other).d)
        return P(dict(d))

    __radd__ = __add__

    def __neg__(self):
        return P({m: -a for m, a in self.d.items()})

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) - self

    def __mul__(self, other):
        d = Counter()
        for m, a in self.d.items():
            for k, b in P(other).d.items():
                d[tuple(sorted(m + k))] += a * b
        return P(dict(d))

    __rmul__ = __mul__

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        ans = P(1)
        for _ in range(k):
            ans *= self
        return ans

    def diff(self, var):
        return P({
            m[:m.index(var)] + m[m.index(var) + 1:]: a * m.count(var)
            for m, a in self.d.items() if var in m
        })


def var(names):
    return tuple(P(s) for s in names.split())


def seed():
    # Integral of x^4 (1-x)^4 / (1+x^2) on [0,1] equals 22/7 - pi > 0.
    x = P("x")
    h = x**6 - 4 * x**5 + 5 * x**4 - 4 * x**2 + 4
    assert x**4 * (1 - x)**4 == (1 + x * x) * h - 4
    assert sum(a / (len(m) + 1) for m, a in h.d.items()) == Q(22, 7)
    # 1.1 * (22/7) < 2*sqrt(3) => 2*sqrt(3)/pi > 1.1 > 1.
    assert Q(11, 10)**2 * Q(22, 7)**2 < 12
    # At d = 2*pi/sqrt(3), (sqrt(3) d^2 / 2) / (4*pi) = pi / (2*sqrt(3)).
    assert Q(4, 3) * Q(1, 2) * Q(1, 4) * 3 == Q(1, 2)
    # Two excursions of length d exceed 2*pi since 4*(4/3) > 4.
    assert 4 * Q(4, 3) > 4
    # Triangular lattice 3-coloring: opposite vertices across any edge match mod 3.
    for i, j in product(range(3), repeat=2):
        assert (i * i + i * j + j * j - (i - j)**2) % 3 == 0
        assert len({(i - j) % 3, (i + 1 - j) % 3, (i - j - 1) % 3}) == 3
    for (i, j), (k, l) in [((0, 0), (1, 1)), ((1, 0), (-1, 1)), ((0, 1), (1, -1))]:
        assert (i - j - k + l) % 3 == 0
    i, j = var("i j")
    assert 4 * (i * i + i * j + j * j) == (2 * i + j)**2 + 3 * j * j
    # Cap parallel radius derivative 1 + u V' >= 1 - 2/3 = 1/3.
    assert 1 - Q(2, 3) == Q(1, 3)
    # Conformal exponent at infinity under w = 1/z: 2*(4/3) - 4 = -4/3.
    assert 2 * Q(4, 3) - 4 == -Q(4, 3)
    # 2D conformal Ricci tensor for exp(2V) |dx|^2 from Christoffels.
    dv = var("V0 V1")
    ddv = [[P("V%d%d" % tuple(sorted((a, b)))) for b in range(2)]
           for a in range(2)]

    def gamma(k, a, b, vec=dv):
        return (k == a) * vec[b] + (k == b) * vec[a] - (a == b) * vec[k]

    for a, b in product(range(2), repeat=2):
        ric = sum(gamma(k, a, b, ddv[k]) - gamma(k, a, k, ddv[b]) for k in range(2))
        ric += sum(gamma(k, k, l) * gamma(l, a, b) - gamma(k, b, l) * gamma(l, a, k)
                   for k, l in product(range(2), repeat=2))
        assert ric == -(a == b) * (ddv[0][0] + ddv[1][1])


def slice_identities():
    # Contract normal Christoffel terms at a spatial orthonormal frame.
    H, Hp, Asq, Rk, Aij, Apij, A2ij = var("H Hp Asq Rk Aij Apij A2ij")
    for sig in (-1, 1):
        ric_ww = -Hp - Asq
        ext_ij = -sig * Apij + H * (-sig * Aij) - 2 * (-sig * A2ij)
        assert ext_ij == -sig * (Apij + H * Aij - 2 * A2ij)
        tr_ext = -sig * (Hp + 2 * Asq + H**2 - 2 * Asq)
        assert sig * ric_ww + Rk + tr_ext == Rk - sig * (2 * Hp + H**2 + Asq)

    # Full coordinate-level Ricci verification in spatial dimensions 2 and 3.
    for d in (2, 3):
        inds = range(1, d + 1)
        coords = range(d + 1)

        def A(a, b):
            return P("A%d%d" % tuple(sorted((a, b))))

        def dA(k, a, b):
            return P("B%d%d%d" % ((k,) + tuple(sorted((a, b)))))

        for sig in (-1, 1):
            def G(k, a, b):
                if k == 0 and a * b:
                    return -sig * A(a, b)
                if k and (not a) != (not b):
                    return A(k, a + b)
                return P(0)

            def D(l, k, a, b):
                if k == 0 and a * b:
                    return -sig * dA(l, a, b)
                if k and (not a) != (not b):
                    return dA(l, k, a + b) - (l == 0) * 2 * sum(
                        A(k, s) * A(s, a + b) for s in inds
                    )
                if k * a * b and l == 0:
                    return dA(a, k, b) + dA(b, k, a) - dA(k, a, b)
                return P(0)

            for a, b in product(coords, repeat=2):
                ric = sum(D(k, k, a, b) - D(b, k, a, k) for k in coords)
                ric += sum(G(k, k, l) * G(l, a, b) - G(k, b, l) * G(l, a, k)
                           for k, l in product(coords, repeat=2))
                if a * b:
                    want = -sig * (
                        dA(0, a, b) + sum(
                            A(k, k) * A(a, b) - 2 * A(a, k) * A(k, b) for k in inds
                        )
                    )
                elif a + b:
                    want = sum(dA(k, a + b, k) - dA(a + b, k, k) for k in inds)
                else:
                    want = -sum(dA(0, k, k) for k in inds) + sum(
                        A(i1, j1)**2 for i1, j1 in product(inds, repeat=2)
                    )
                assert ric == want


def join():
    m, X, K, Z, W = var("m X K Z W")
    n = m + 3
    # X = sin^2(t), Y = cos^2(t), Z = b^(-2), W = sin(t) cos(t) b' / b^3.
    Y = 1 - X
    Hscaled = 2 * Y - m * X
    Hprime_scaled = Z * (-2 * Y - m * X) - Hscaled * W
    Asq_scaled = Z * (2 * Y**2 + m * X**2)
    R = 2 * K * Y + m * (m - 1) * X - 2 * Hprime_scaled - Z * Hscaled**2 - Asq_scaled
    assert R == n * (n - 1) * Z * X * Y + 2 * (K - Z) * Y + (1 - Z) * m * (m - 1) * X + 2 * Hscaled * W
    # Perturbation inside the constant-b plateau where u varies.
    H, f, ft, U, F2 = var("H f ft cot F2")
    assert -(2 * ft + (H + f)**2 - H**2 + 2 * U * f + F2) == -(2 * ft + 2 * H * f + f * f + 2 * U * f + F2)
    # Scalar and volume constants.
    assert 2 * 2**2 == 8 and 2 * 2 == 4
    assert Q(1, 2)**2 * Q(1, 2) * Q(1, 3) == Q(1, 24)
    assert -3 + Q(3, 2) == -Q(3, 2)
    # n(n-1) >= n^2/2 for integer n >= 2.
    k = P("k")
    assert (k + 2) * (k + 1) - Q(1, 2) * (k + 2)**2 == (k + 2) * k * Q(1, 2)


def oscillation():
    X, L, U, v, w = var("X L U v w")
    p2, a2 = L * U, (1 - L) * (1 - U)
    assert 1 + p2 - a2 == L + U
    assert X * (1 - X) - p2 * (1 - X) - a2 * X == (X - L) * (U - X)
    # Constant-t condition.
    assert X * v**2 + (1 - X) * v**2 == v**2
    # Radial oscillation with v = sin^2(parameter).
    Y = L + (U - L) * v
    assert Y.diff("v")**2 * 4 * v * (1 - v) == 4 * (Y - L) * (U - Y)
    # Tangent substitution for angular advance.
    assert (1 - L) * (1 + w**2) - (U - L) * w**2 == (1 - L) + (1 - U) * w**2
    # Primitive of (A + B w^2)^(-1) = arctan(w sqrt(B/A)) / sqrt(A B).
    u, sqb = var("sqrtA sqrtB")
    A, B = u**2, sqb**2
    assert (w * sqb).diff("w") * u * (A + B * w**2) == u * sqb * (u**2 + (w * sqb)**2)
    # Truncation bounds at rho = n^(-5) for n >= 2.
    assert Q(1, 2) - Q(1, 2**8) >= Q(1, 4)
    assert 2 * Q(1, 2**4) <= Q(1, 2)
    assert 2 * 2 * 2 == 8
    assert 1 - 9 * Q(1, 2**8) > 0
    # Combining comparison length and angular repayment.
    r, C2, pi = var("nrho C2 pi")
    assert (pi - 8 * r) + pi * (1 - C2) == 2 * pi - 8 * r - pi * C2


def collar_and_energy_conditions():
    n, D, E, S, R, K, F = var("n D E S R K F")
    # Collar scalar curvature identity.
    assert R - 2 * n * (E - D**2) - (n * D)**2 - n * D**2 - S == (
        R - 2 * n * E - n * (n - 1) * D**2 - S
    )
    # Matching r(w) = r0(1 + delta w^2 / L0^2) to mu_0(r).
    r0, delta, w, W = var("r0 delta w W")  # W = L0^(-2)
    r = r0 * (1 + delta * w * w * W)
    assert r.diff("w")**2 == 4 * delta * r0 * (r - r0) * W
    # Tail scalar curvature R_sp = n mu'(r) / r^n.
    u, r, t, z = var("u r mu mup")  # u = r^(1-n)
    assert n * (n - 1) * (1 - (1 - t * u)) - n * (-r * z * u + (n - 1) * t * u) == n * r * z * u
    # Tail mu = mu_inf - k/r and ADM flux.
    k, M = var("k M")
    assert (r * M - k).diff("r") * r - (r * M - k) == k
    Fr, V = var("Fr V")  # V = 1/r
    assert (Fr + F * V * ((n + 1) - 1)) - Fr == n * F * V
    # Second variation of area on graph w = lambda f.
    a, b = var("a b")
    assert 2 * (n * a + Q(1, 2) * b) == 2 * n * a + b

    # At T=0, verify G_00, G_ij, Ric_00, Ric_ij (scaled by 2n).
    trP = -2 * n * R + (n + 1) * R
    assert -trP == (n - 1) * R          # 2n * Ric_00 = (n-1) R_q > 0 (for n >= 2)
    scalar = trP + (n + 1) * R          # 2n * R_gbar = 2 R_q
    assert scalar == 2 * R
    assert -trP + scalar * Q(1, 2) == n * R  # 2n * G_00 = n R_q => G_00 = R_q / 2
    assert R - scalar * Q(1, 2) == 0    # 2n * G_ij = 0
    # Strict SEC at T=0 for u = (1, V) with |V|^2 = s2 in [0, 1]:
    # 2n * Ric(u, u) = (n-1) R + s2 * R > 0 for all n >= 2, R > 0, s2 >= 0.
    s2 = P("s2")
    assert (-trP) + R * s2 == R * (n - 1 + s2)

    # Contracted Bianchi cancellation for linear-in-T momentum:
    # div_q(P) - d(tr_q P) = (-1/2 + 1/(2n) + (n-1)/(2n)) dR_q == 0 (scaled by 2n).
    dR = P("dR")
    assert (-n + 1 + (n - 1)) * dR == 0

    # Decay ordering 2n + 2 >= n + 3 for n >= 2, and 2n + 3 > n + 2.
    assert (2 * n + 2) - (n + 3) == n - 1
    assert (2 * n + 3) - (n + 2) == n + 1

    # CGP eq. (1.9) vs Schwarzschild-normalized eq. (4.28):
    # (16 pi (2pi)^(n-1)) / (32 pi^n) = 2^(n-2).
    for dim_n in range(2, 12):
        assert Q(16 * (2 ** (dim_n - 1)), 32) == 2 ** (dim_n - 2)

    # Remark 5 (strict theta_- < 0): monotonicity of r'(w)/r(w) = 2 delta w / (L0^2 + delta w^2).
    # Numerator of d/dw [r'/r] is 2 delta (L0^2 - delta w^2) > 0 for 0 <= w <= L0 and delta <= 1/2.
    L0 = P("L0")
    num = 2 * delta * w
    den = L0**2 + delta * w**2
    assert num.diff("w") * den - num * den.diff("w") == 2 * delta * (L0**2 - delta * w**2)
    # Null expansions at w = w_* where chi = 1 and kappa = r'/r:
    kap = P("kap")
    theta_plus = -n * kap + n * kap
    theta_minus = -n * kap - n * kap
    assert theta_plus == 0 and theta_minus == -2 * n * kap


def cuts():
    # Scalar curvature of doubly warped metric dx^2 + A^2 sigma_2 + B^2 sigma_m.
    a, aa, i, b, bb, j, m = var("a aa i b bb j m")
    H = 2 * a + m * b
    Hprime = 2 * (aa - a * a) + m * (bb - b * b)
    R = 2 * i + m * (m - 1) * j - 2 * Hprime - H**2 - (2 * a * a + m * b * b)
    assert R == -4 * aa - 2 * m * bb + 2 * (i - a * a) + m * (m - 1) * (j - b * b) - 4 * m * a * b

    # Collar warped scalar curvature R_h + [m(m-1)(1 - f'^2) - 2m f f''] / f^2.
    # For the cap b(z) = e b_0(z/e): b' = b_0', b'' = b_0'' / e, so b b'' = b_0 b_0'' and b^2 = e^2 b_0^2.
    f, fp, fpp = var("f fp fpp")
    assert m * (m - 1) - 2 * m * (fpp * f - fp**2) - (m * fp)**2 - m * fp**2 == (
        m * (m - 1) * (1 - fp**2) - 2 * m * f * fpp
    )
    e_var, b0, b0p, b0pp = var("e b0 b0p b0pp")
    # Multiply R_cap - 2 by e^2 b_0^2 with b = e b_0, b' = b_0', e b'' = b_0'':
    assert m * (m - 1) - 2 * m * (b0 * b0pp - b0p**2) - (m * b0p)**2 - m * b0p**2 == (
        m * (m - 1) * (1 - b0p**2) - 2 * m * b0 * b0pp
    )
    # Positive numerator margin for m >= 2 when |f'| <= 1/2, |f f''| <= 1/8.
    u = P("u")
    assert (u + 2) * (u + 1) * Q(1, 4) - (u + 2) * Q(1, 4) == u * (u + 2) * Q(1, 4)
    # At m = 1 (D = 6), fiber curvature coefficient m(m-1) vanishes identically.
    assert 1 * (1 - 1) == 0

    # Binary de Bruijn directed graph edge-visit uniformity for k = 2..8.
    k = P("k")
    assert 2 * k - (k + 1) == k - 1
    for l in range(2, 9):
        count = 1 << l
        words = range(count)
        edges = Counter((v, (2 * v + r) % count) for v in words for r in (0, 1))
        assert len(edges) == 2 * count
        assert all(t == 2 for t in Counter(y for x, y in edges).values())
        visits = Counter()
        for x, y in product(words, repeat=2):
            v = x
            for s in reversed(range(l)):
                w = (2 * v + ((y >> s) & 1)) % count
                visits[v, w] += 1
                v = w
            assert v == y
        assert visits == Counter({e: l * (count // 2) for e in edges})

    # Balanced-cut algebra and volume margin checks.
    x, y, p, n = var("x y p n")
    assert x * (1 - y) - x * (1 - x) == x * (x - y)
    assert x * (1 - x) + (1 - x) * x == 2 * x * (1 - x)
    assert 1 + 3 * Q(1, 40) < Q(11, 10)
    assert Q(1, 3) - Q(1, 10) > Q(1, 5)
    assert Q(2, 3) + Q(1, 10) < Q(4, 5)
    assert p * (1 - p) - Q(4, 25) == (p - Q(1, 5)) * (Q(4, 5) - p)
    assert 2 * Q(4, 25) == Q(8, 25)
    assert n - (n - 1) == 1

    # Verify CGP Conjecture 6 coefficient at N=2 (D=5): 32 pi / 3 * 1^(3/2) * 2^(-1) = 16 pi / 3.
    assert Q(32, 3) * Q(1, 2) == Q(16, 3)


if __name__ == "__main__":
    for test in [seed, slice_identities, join, oscillation, collar_and_energy_conditions, cuts]:
        test()
        print("PASS", test.__name__)
    print("All exact rational and symbolic checks passed.")
