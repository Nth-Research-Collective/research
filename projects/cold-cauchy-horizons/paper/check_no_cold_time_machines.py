#!/usr/bin/env python3
"""Exact checks of example metrics and identities.

Standard library only, one CPU core, a few seconds.  All arithmetic is exact
(fractions.Fraction); the only irrational quantities, in check 6, are enclosed
between rational bounds computed with integer square roots.

These checks cover finite metric and curvature identities.  They do not prove
the analytic arguments.  Some checks concern examples that the paper does not
use.  See check_misner_endpoint.py for the Misner slab maximum.

A Ricci tensor is computed from the exact 2-jet of the metric at a rational
point.  No derivative is approximated.
"""
from fractions import Fraction as F
from math import isqrt
import random
import sys

RNG = random.Random(20261221)
RESULTS = []


def report(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name + (("  [" + detail + "]") if detail else ""))


def rat(lo=-3, hi=3, den=7):
    """random rational in [lo, hi]"""
    d = RNG.randint(1, den)
    return F(RNG.randint(lo * d, hi * d), d)


def nonzero(lo=-3, hi=3, den=7):
    while True:
        x = rat(lo, hi, den)
        if x != 0:
            return x


# --------------------------------------------------------------------------
# exact 2-jets: value, gradient, Hessian of a function at one point
# --------------------------------------------------------------------------
class Jet:
    __slots__ = ("v", "d", "h")

    def __init__(self, v, d, h):
        self.v, self.d, self.h = v, d, h

    @staticmethod
    def const(c, n):
        return Jet(F(c), [F(0)] * n, [[F(0)] * n for _ in range(n)])

    @staticmethod
    def var(i, x):
        n = len(x)
        j = Jet.const(x[i], n)
        j.d[i] = F(1)
        return j

    def _lift(self, o):
        return o if isinstance(o, Jet) else Jet.const(o, len(self.d))

    def __add__(self, o):
        o = self._lift(o)
        n = len(self.d)
        return Jet(self.v + o.v, [self.d[i] + o.d[i] for i in range(n)],
                   [[self.h[i][j] + o.h[i][j] for j in range(n)] for i in range(n)])
    __radd__ = __add__

    def __neg__(self):
        return self * F(-1)

    def __sub__(self, o):
        return self + (-self._lift(o))

    def __rsub__(self, o):
        return self._lift(o) - self

    def __mul__(self, o):
        o = self._lift(o)
        n = len(self.d)
        a, b = self, o
        return Jet(a.v * b.v, [a.d[i] * b.v + a.v * b.d[i] for i in range(n)],
                   [[a.h[i][j] * b.v + a.d[i] * b.d[j] + a.d[j] * b.d[i] + a.v * b.h[i][j]
                     for j in range(n)] for i in range(n)])
    __rmul__ = __mul__

    def inv(self):
        n = len(self.d)
        a = self
        i1 = 1 / a.v
        i2 = i1 * i1
        i3 = i2 * i1
        return Jet(i1, [-a.d[i] * i2 for i in range(n)],
                   [[-a.h[i][j] * i2 + 2 * a.d[i] * a.d[j] * i3 for j in range(n)] for i in range(n)])

    def __truediv__(self, o):
        return self * self._lift(o).inv()

    def __rtruediv__(self, o):
        return self._lift(o) * self.inv()


def inverse(m):
    n = len(m)
    a = [[F(m[i][j]) for j in range(n)] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        q = a[c][c]
        a[c] = [x / q for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def det(m):
    n = len(m)
    a = [[F(x) for x in row] for row in m]
    s = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            a[c], a[p] = a[p], a[c]
            s = -s
        s *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return s


def geometry(metric, x):
    """metric(list of coordinate jets) -> matrix of jets.  Returns g, ginv, Gamma, Ric at x."""
    n = len(x)
    X = [Jet.var(i, x) for i in range(n)]
    G = metric(X)
    G = [[G[i][j] if isinstance(G[i][j], Jet) else Jet.const(G[i][j], n) for j in range(n)] for i in range(n)]
    g = [[G[i][j].v for j in range(n)] for i in range(n)]
    assert all(g[i][j] == g[j][i] for i in range(n) for j in range(n))
    gi = inverse(g)
    R = range(n)
    dg = [[[G[i][j].d[k] for k in R] for j in R] for i in R]          # dg[i][j][k] = d_k g_ij
    dd = [[[[G[i][j].h[k][l] for l in R] for k in R] for j in R] for i in R]
    low = [[[(dg[j][l][i] + dg[i][l][j] - dg[i][j][l]) / 2 for l in R] for j in R] for i in R]
    Gam = [[[sum(gi[k][l] * low[i][j][l] for l in R) for k in R] for j in R] for i in R]   # Gam[i][j][k]=Gamma^k_ij
    # d_m g^{kl}
    dgi = [[[-sum(gi[k][a] * dg[a][b][m] * gi[b][l] for a in R for b in R) for m in R] for l in R] for k in R]

    def dGam(m, i, j, k):
        s = F(0)
        for l in R:
            s += dgi[k][l][m] * low[i][j][l]
            s += gi[k][l] * (dd[j][l][i][m] + dd[i][l][j][m] - dd[i][j][l][m]) / 2
        return s
    Ric = [[F(0)] * n for _ in R]
    for i in R:
        for j in R:
            s = F(0)
            for k in R:
                s += dGam(k, i, j, k) - dGam(j, i, k, k)
                for l in R:
                    s += Gam[k][l][k] * Gam[i][j][l] - Gam[j][l][k] * Gam[i][k][l]
            Ric[i][j] = s
    return g, gi, Gam, Ric


def quad(m, a, b=None):
    b = a if b is None else b
    n = len(a)
    return sum(m[i][j] * a[i] * b[j] for i in range(n) for j in range(n))


def sphere_block(X, idx, R2):
    """round sphere of radius^2 = R2 in stereographic coordinates X[idx]"""
    s = Jet.const(1, len(X))
    for i in idx:
        s = s + X[i] * X[i]
    return 4 * R2 / (s * s)


# --------------------------------------------------------------------------
# 1-4.  The cold model: (dS_2 / Z) x S^{n-1}
# --------------------------------------------------------------------------
def cold_metric(lam, rho, m):
    """g = 2 dv dr + lam r^2 dv^2 + round S^m with Ric = rho g_S   (n = m + 1)"""
    R2 = F(m - 1) / rho

    def metric(X):
        n = 2 + m
        G = [[F(0)] * n for _ in range(n)]
        G[0][0] = lam * X[1] * X[1]
        G[0][1] = G[1][0] = F(1)
        b = sphere_block(X, range(2, n), R2)
        for i in range(2, n):
            G[i][i] = b
        return G
    return metric


def check_cold_model():
    ok = True
    pts = 0
    for m in (2, 3, 4):
        for _ in range(6):
            lam, rho = nonzero(1, 4) + 1, nonzero(1, 4) + 1
            x = [rat() for _ in range(2 + m)]
            g, gi, Gam, Ric = geometry(cold_metric(lam, rho, m), x)
            for i in range(2 + m):
                for j in range(2 + m):
                    want = (lam if (i < 2 and j < 2) else rho) * g[i][j]
                    ok &= Ric[i][j] == want
            pts += 1
    report("1  Ric = lam*g(dS_2) + rho*g(S^{n-1}) for the cold model, n = 3,4,5", ok, f"{pts} exact points")
    # Einstein case: rho = lam gives Ric = lam g  (Nariai, Lambda = lam in 3+1)
    lam = F(5, 3)
    x = [F(1, 2), F(-2, 3), F(1, 5), F(3, 7)]
    g, gi, Gam, Ric = geometry(cold_metric(lam, lam, 2), x)
    report("1b rho = lam, n = 3: vacuum with Lambda = lam (Nariai quotient)",
           all(Ric[i][j] == lam * g[i][j] for i in range(4) for j in range(4)))

    # horizon r = 0: V = -d_v is geodesic, H totally geodesic, V null
    ok = True
    for m in (2, 3):
        lam, rho = F(2, 3), F(7, 4)
        x = [rat(), F(0)] + [rat() for _ in range(m)]
        g, gi, Gam, Ric = geometry(cold_metric(lam, rho, m), x)
        ok &= g[0][0] == 0
        ok &= all(Gam[0][0][k] == 0 for k in range(2 + m))          # nabla_V V = 0 : surface gravity zero
        # second fundamental form of {r=0}: component d_r of nabla_X Y for X,Y tangent
        tang = [0] + list(range(2, 2 + m))
        ok &= all(Gam[i][j][1] == 0 for i in tang for j in tang)
    report("2  {r=0} is null, totally geodesic, with geodesic generator field (kappa = 0)", ok)

    # energy conditions: Ric(X,X) = -lam + (rho-lam) sh^2 sin^2
    ok = True
    for _ in range(300):
        lam = F(RNG.randint(1, 9), RNG.randint(1, 9))
        rho = lam + F(RNG.randint(0, 9), RNG.randint(1, 9))
        t = F(RNG.randint(-8, 8), 9)                                 # rational hyperbola
        ch, sh = (1 + t * t) / (1 - t * t), 2 * t / (1 - t * t)
        w = rat()
        co, si = (1 - w * w) / (1 + w * w), 2 * w / (1 + w * w)
        val = lam * (-ch * ch + sh * sh * co * co) + rho * sh * sh * si * si
        ok &= val == -lam + (rho - lam) * sh * sh * si * si and val >= -lam
        # null vector e0 + (co e1 + si e_S)
        nul = lam * (-1 + co * co) + rho * si * si
        ok &= nul == (rho - lam) * si * si and nul >= 0
    report("3  cold model: Ric(X,X) >= -lam on unit timelike X, NEC holds iff rho >= lam", ok, "300 exact cases")
    # DEC: G = Ric - (R/2) g has energy density (n-1)rho/2 and pressures -(n-1)rho/2, -(lam + (n-3)rho/2)
    ok = True
    for n in range(3, 9):
        for _ in range(20):
            lam = F(RNG.randint(1, 9), RNG.randint(1, 9))
            rho = lam + F(RNG.randint(0, 9), RNG.randint(1, 9))
            S = 2 * lam + (n - 1) * rho
            eps = -(lam - S / 2)
            p2, pS = lam - S / 2, rho - S / 2
            ok &= eps == (n - 1) * rho / 2 and p2 == -eps and pS == -(lam + (n - 3) * rho / 2)
            ok &= eps >= abs(p2) and eps >= abs(pS)
    report("3b cold model: dominant energy condition holds for rho >= lam", ok)

    # area/volume ratio of slices r = -r0, squared:  Area^2 = lam r0^2 (L vol)^2, Vol = r0 L vol
    ok = True
    for _ in range(50):
        lam, r0 = F(RNG.randint(1, 9), RNG.randint(1, 9)), F(RNG.randint(1, 9), RNG.randint(1, 9))
        area2, vol2 = lam * r0 * r0, r0 * r0
        n = RNG.randint(1, 8)
        ok &= area2 == lam * vol2 and area2 <= n * lam * vol2
    report("4  cold model: (Area/Vol)^2 = lam <= n*Lam0 with Lam0 = lam (equality iff n = 1)", ok)
    # curve (v,r) = (s, y(s)), y = 1/(k(s+s0)): g(x',x') = -(2k - lam) y^2
    ok = True
    for _ in range(200):
        lam = F(RNG.randint(1, 9), RNG.randint(1, 9))
        k = (1 + lam) / 2 + F(RNG.randint(0, 5), 3)
        y = F(RNG.randint(1, 9), RNG.randint(1, 9))
        dv, dr = F(1), -k * y * y                                    # r = y, y' = -k y^2
        nrm = 2 * dv * dr + lam * y * y * dv * dv
        ok &= nrm == -(2 * k - lam) * y * y and nrm <= -y * y
    report("4b cold model: explicit curve has -g(x',x') = (2k-lam) y^2 >= y^2 (infinite length)", ok)


# --------------------------------------------------------------------------
# 5-6.  Charged Taub-NUT (Brill): g = 2 w dr - f w^2 + (r^2+l^2) dOmega^2
# --------------------------------------------------------------------------
def nut_metric(m, l, q2):
    def metric(X):
        v, r, x, y = X
        s = 1 + x * x + y * y
        f = (r * r - 2 * m * r - l * l + q2) / (r * r + l * l)
        # w = dv + 2 l A,  A = 2 (x dy - y dx)/s,  dA = area form of the unit sphere
        a = [Jet.const(1, 4), Jet.const(0, 4), -4 * l * y / s, 4 * l * x / s]
        G = [[-(f * a[i] * a[j]) for j in range(4)] for i in range(4)]
        for i in range(4):
            G[i][1] = G[i][1] + a[i]
            G[1][i] = G[1][i] + a[i]
        b = 4 * (r * r + l * l) / (s * s)
        G[2][2] = G[2][2] + b
        G[3][3] = G[3][3] + b
        return G
    return metric


def check_nut():
    ok = True
    sec = True
    for c in range(24):
        m, l = rat(0, 3), nonzero(1, 3)
        q2 = F(0) if c % 3 == 0 else F(RNG.randint(1, 9), RNG.randint(1, 9))
        x = [rat(), rat(), rat(), rat()]
        g, gi, Gam, Ric = geometry(nut_metric(m, l, q2), x)
        r = x[1]
        E = q2 / (r * r + l * l) ** 2
        s = 1 + x[2] ** 2 + x[3] ** 2
        b = 4 * (r * r + l * l) / (s * s)
        for i in range(4):
            for j in range(4):
                sph = b if (i == j and i >= 2) else F(0)
                ok &= Ric[i][j] == -E * (g[i][j] - sph) + E * sph
        # SEC on a random timelike vector
        for _ in range(20):
            X = [rat() for _ in range(4)]
            if quad(g, X) < 0:
                sec &= quad(Ric, X) >= 0
    report("5  charged Taub-NUT: Ric = E(-g_2 + g_S), E = q^2/(r^2+l^2)^2; vacuum if q = 0", ok, "24 exact points")
    report("5b charged Taub-NUT satisfies the strong energy condition", sec)
    # horizon r = r_+: nabla_V V = -f'(r_+)/2 V for V = -d_v, f'(r_+) = (r_+ - r_-)/(r_+^2 + l^2)
    ok = True
    cnt = 0
    while cnt < 12:
        rm, d, l = rat(-3, 1), F(RNG.randint(1, 9), RNG.randint(1, 5)), nonzero(1, 3)
        rp = rm + d
        m = (rp + rm) / 2
        q2 = rp * rm + l * l                                         # roots r_-, r_+ of r^2-2mr-l^2+q2
        if q2 < 0:
            continue
        cnt += 1
        x = [rat(), rp, rat(), rat()]
        g, gi, Gam, Ric = geometry(nut_metric(m, l, q2), x)
        ok &= g[0][0] == 0
        fp = (rp - rm) / (rp * rp + l * l)
        ok &= Gam[0][0][0] == fp / 2 and all(Gam[0][0][k] == 0 for k in (1, 2, 3))
        tang = [0, 2, 3]
        # tangent space of {r = r_+}; normal covector is dr
        ok &= all(Gam[i][j][1] == 0 for i in tang for j in tang)
        kappa = -fp / 2
        ok &= kappa < 0
    report("5c H = {r = r_+} is totally geodesic with kappa = -(r_+-r_-)/(2(r_+^2+l^2)) < 0", ok, "12 exact cases")


def check_nut_maxwell():
    """A_em = q r/(r^2+l^2) * (dv + 2 l A) solves Maxwell, and Ric = 2 F_ac F_b^c - g_ab F^2/2."""
    ok_max = ok_ein = True
    for c in range(8):
        m, l, q = rat(0, 3), nonzero(1, 3), nonzero(1, 3)
        x = [rat(), rat(), rat(), rat()]
        g, gi, Gam, Ric = geometry(nut_metric(m, l, q * q), x)
        X = [Jet.var(i, x) for i in range(4)]
        v, r, a, b = X
        s = 1 + a * a + b * b
        phi = q * r / (r * r + l * l)
        pot = [phi, Jet.const(0, 4), phi * (-4 * l * b / s), phi * (4 * l * a / s)]
        R = range(4)
        Fd = [[pot[j].d[i] - pot[i].d[j] for j in R] for i in R]                       # F_ij
        dF = [[[pot[j].h[i][k] - pot[i].h[j][k] for k in R] for j in R] for i in R]    # d_k F_ij
        for j in R:                                                                    # nabla^i F_ij
            t = F(0)
            for i in R:
                for k in R:
                    t += gi[i][k] * (dF[i][j][k]
                                     - sum(Gam[k][i][e] * Fd[e][j] + Gam[k][j][e] * Fd[i][e] for e in R))
            ok_max &= t == 0
        FF = [[sum(Fd[i][k] * Fd[j][e] * gi[k][e] for k in R for e in R) for j in R] for i in R]
        F2 = sum(FF[i][j] * gi[i][j] for i in R for j in R)
        ok_ein &= all(Ric[i][j] == 2 * FF[i][j] - g[i][j] * F2 / 2 for i in R for j in R)
        ok_ein &= any(Fd[i][j] != 0 for i in R for j in R)           # the field is not trivially zero
    report("5d charged Taub-NUT: Maxwell equations for A = q r/(r^2+l^2) w", ok_max, "8 exact points")
    report("5e charged Taub-NUT: Einstein equations Ric = 2 F_ac F_b^c - g F^2/2", ok_ein, "8 exact points")


SC = 10 ** 24


def sqrt_lo(x):
    x = F(x)
    return F(isqrt(x.numerator * SC * SC // x.denominator), SC)


def sqrt_hi(x):
    x = F(x)
    return F(isqrt(x.numerator * SC * SC // x.denominator) + 1, SC)


def slice_bounds(rm, rp, l, r, N=48):
    """rational enclosures (c_lo, c_hi, T_lo, T_hi) for the slice {r} of charged Taub-NUT.

    With p(r) = (r_+ - r)(r - r_-)(r^2+l^2) the slice has area const*sqrt(p) and
    contraction c = -p'/(2 sqrt(p) (r^2+l^2)); it is critical for I_c with this c.
    Remaining time T = int_r^{r_+} sqrt((s^2+l^2)/((r_+-s)(s-r_-))) ds."""
    p = (rp - r) * (r - rm) * (r * r + l * l)
    dp = -(r - rm) * (r * r + l * l) + (rp - r) * (r * r + l * l) + (rp - r) * (r - rm) * 2 * r
    if dp >= 0:
        return None                                                  # slice not contracting
    c_hi = -dp / (2 * sqrt_lo(p) * (r * r + l * l))
    c_lo = -dp / (2 * sqrt_hi(p) * (r * r + l * l))
    T_hi = T_lo = F(0)
    for i in range(N):
        # s = r_+ - (r_+-r) u^2 removes the endpoint singularity; s0 <= s <= s1
        u0, u1 = F(i, N), F(i + 1, N)
        s0, s1 = rp - (rp - r) * u1 * u1, rp - (rp - r) * u0 * u0
        big = max(s0 * s0, s1 * s1) + l * l
        small = (F(0) if s0 <= 0 <= s1 else min(s0 * s0, s1 * s1)) + l * l
        T_hi += sqrt_hi((rp - r) * big / (s0 - rm)) * 2 * (u1 - u0)
        T_lo += sqrt_lo((rp - r) * small / (s1 - rm)) * 2 * (u1 - u0)
    return c_lo, c_hi, T_lo, T_hi


def check_nut_bound():
    """Remaining proper time after a slice with contraction c is <= n/c = 3/c when q^2 >= 0."""
    ok = True
    worst = F(0)
    cases = 0
    for (rm, rp, l) in ((F(-1), F(1), F(1)), (F(-1, 2), F(2), F(1)), (F(-3), F(1, 3), F(1)),
                        (F(0), F(1), F(3, 2)), (F(-1), F(5), F(5, 2)), (F(1, 2), F(3, 5), F(1))):
        assert rp * rm + l * l >= 0                                  # q^2 >= 0: real charge, SEC holds
        for j in range(1, 20):
            b = slice_bounds(rm, rp, l, rm + (rp - rm) * F(j, 20))
            if b is None:
                continue
            cases += 1
            worst = max(worst, b[1] * b[3])
            ok &= b[1] * b[3] <= 3
    report("6  charged Taub-NUT, q^2 >= 0: remaining time after a slice of contraction c is <= 3/c", ok,
           f"{cases} slices, largest rational upper bound of c*T = {float(worst):.4f}")
    # negative control: q^2 = r_+ r_- + l^2 < 0 violates the energy condition and the bound
    best = F(0)
    for j in range(1, 20):
        b = slice_bounds(F(-1), F(5), F(1, 2), F(-1) + 6 * F(j, 20))
        if b is not None:
            best = max(best, b[0] * b[2])
    report("6b negative control: with q^2 = -19/4 < 0 (SEC violated) the bound fails", best > 3,
           f"rational lower bound of c*T = {float(best):.4f} > 3")


# --------------------------------------------------------------------------
# 7-8.  Misner space and the null torus
# --------------------------------------------------------------------------
def check_flat():
    ok = True
    for n in (1, 2, 3):
        for _ in range(4):
            k = nonzero(1, 4)

            def misner(X, k=k, n=n):
                N = n + 1
                G = [[F(0)] * N for _ in range(N)]
                G[0][0] = -2 * k * X[1]                               # r<0: d_v spacelike
                G[0][1] = G[1][0] = F(1)
                for i in range(2, N):
                    G[i][i] = F(1)
                return G
            x = [rat() for _ in range(n + 1)]
            g, gi, Gam, Ric = geometry(misner, x)
            ok &= all(Ric[i][j] == 0 for i in range(n + 1) for j in range(n + 1))
            x[1] = F(0)
            g, gi, Gam, Ric = geometry(misner, x)
            # V = -d_v future directed (d_r future): nabla_V V = Gamma^v_vv d_v = -k... V
            ok &= Gam[0][0][0] == k and all(Gam[0][0][j] == 0 for j in range(1, n + 1))
    report("7  Misner space 2dvdr - 2k r dv^2 + dy^2: Ricci-flat, kappa = -k < 0 for V = -d_v", ok)

    # The old test checked the unconstrained quadratic, not the slab.
    # The stationary point is outside the slab for tau_S=1 and c=1/2.
    from check_misner_endpoint import functional

    ok = True
    for c, expected in ((F(1, 2), F(1)), (F(1), F(1)), (F(2), F(1, 2))):
        tau_s = F(1)
        tau_star = min(tau_s, 1 / c)
        ok &= tau_star == expected
        ok &= all(functional(tau_star, tau_s, c) >= functional(F(i, 100), tau_s, c)
                  for i in range(101))
    try:
        functional(F(2), F(1), F(1, 2))
    except ValueError:
        rejected_old_maximizer = True
    else:
        rejected_old_maximizer = False
    report("7b Misner space: closed-slab maximizer min(tau_S, 1/c); old infeasible value rejected",
           ok and rejected_old_maximizer)

    def torus(X):
        G = [[F(0)] * 4 for _ in range(4)]
        G[0][1] = G[1][0] = F(1)
        G[2][2] = G[3][3] = F(1)
        return G
    g, gi, Gam, Ric = geometry(torus, [rat() for _ in range(4)])
    report("8  null torus 2dvdr + dy^2: flat, d_v null and geodesic everywhere",
           all(Ric[i][j] == 0 for i in range(4) for j in range(4)) and g[0][0] == 0
           and all(Gam[0][0][k] == 0 for k in range(4)))


# --------------------------------------------------------------------------
# 9.  Stationary horizons: Ricci component and weighted identity
# --------------------------------------------------------------------------
def random_poly(nv, deg=2):
    """random polynomial of degree <= deg in nv variables, as a function on jets"""
    c0 = rat()
    c1 = [rat() for _ in range(nv)]
    c2 = [[rat() for _ in range(nv)] for _ in range(nv)]

    def f(Y):
        s = Jet.const(c0, len(Y[0].d))
        for i in range(nv):
            s = s + c1[i] * Y[i]
            if deg > 1:
                for j in range(i, nv):
                    s = s + c2[i][j] * Y[i] * Y[j]
        return s
    return f


def check_stationary():
    ok1 = ok2 = True
    trials = 0
    while trials < 10:
        ny = 2 if trials % 2 == 0 else 3
        gam = [[None] * ny for _ in range(ny)]
        for i in range(ny):
            for j in range(i, ny):
                p = random_poly(ny)
                gam[i][j] = gam[j][i] = p
        h = [random_poly(ny) for _ in range(ny)]
        FF = random_poly(ny)
        w = random_poly(ny)
        shift = F(40)                                                # makes gamma positive near the point

        def gamma(Y):
            return [[gam[i][j](Y) + (shift if i == j else 0) for j in range(ny)] for i in range(ny)]

        def metric(X):
            r = X[1]
            Y = X[2:]
            N = ny + 2
            G = [[Jet.const(0, N) for _ in range(N)] for _ in range(N)]
            G[0][1] = G[1][0] = Jet.const(1, N)
            G[0][0] = r * r * FF(Y)
            gm = gamma(Y)
            for i in range(ny):
                G[0][2 + i] = G[2 + i][0] = r * h[i](Y)
                for j in range(ny):
                    G[2 + i][2 + j] = gm[i][j]
            return G
        y = [F(RNG.randint(-3, 3), 7) for _ in range(ny)]
        Ys = [Jet.var(i, y) for i in range(ny)]
        gv = [[c.v for c in row] for row in gamma(Ys)]
        # leading principal minors > 0
        if not all(det([row[:k] for row in gv[:k]]) > 0 for k in range(1, ny + 1)):
            continue
        trials += 1
        x = [rat(), F(0)] + y
        g, gi, Gam, Ric = geometry(metric, x)
        # intrinsic quantities of (Y, gamma) at y
        gg, ggi, GamY, RicY = geometry(gamma, y)
        hv = [h[i](Ys) for i in range(ny)]
        R = range(ny)
        div_h = sum(ggi[i][j] * (hv[i].d[j] - sum(GamY[i][j][k] * hv[k].v for k in R)) for i in R for j in R)
        h2 = sum(ggi[i][j] * hv[i].v * hv[j].v for i in R for j in R)
        Fv = FF(Ys).v
        ok1 &= Ric[0][1] == Fv - h2 / 2 + div_h / 2 and Ric[0][0] == 0
        # weighted identity:  e^{2w}(|h|^2/2 - div h/2 - |h+dw|^2)
        #                     = -e^{2w}(|h+dw|^2+|dw|^2)/2 - div(e^{2w} h)/2 ;  divide by e^{2w}
        wj = w(Ys)
        dw = wj.d
        u = [hv[i].v + dw[i] for i in R]
        ip = lambda a, b: sum(ggi[i][j] * a[i] * b[j] for i in R for j in R)
        hvals = [hv[i].v for i in R]
        lhs = h2 / 2 - div_h / 2 - ip(u, u)
        rhs = -(ip(u, u) + ip(dw, dw)) / 2 - (div_h + 2 * ip(dw, hvals)) / 2
        ok2 &= lhs == rhs
    report("9  near-horizon metric: Ric(d_v,d_r) = F - |h|^2/2 + div(h)/2, Ric(d_v,d_v) = 0 at r = 0", ok1,
           "10 random metrics")
    report("9b weighted identity behind the second proof for stationary horizons", ok2)
    # spacelike criterion: slice r = -rho(y): induced metric positive iff F > |h + d ln rho|^2
    ok = True
    for _ in range(200):
        ny = 2
        a, b, d = F(RNG.randint(1, 9)), rat(), F(RNG.randint(1, 9))
        if a * d - b * b <= 0:
            continue
        gm = [[a, b], [b, d]]
        gmi = inverse(gm)
        Fv, rho = rat(-3, 9), F(RNG.randint(1, 9), RNG.randint(1, 9))
        hh, dr = [rat(), rat()], [rat(), rat()]
        ind = [[rho * rho * Fv] + [-dr[i] - rho * hh[i] for i in range(2)]]
        for i in range(2):
            ind.append([-dr[i] - rho * hh[i]] + [gm[i][j] for j in range(2)])
        u = [hh[i] + dr[i] / rho for i in range(2)]
        pos = det(ind) > 0
        ok &= pos == (Fv > quad(gmi, u))
    report("9c slice r = -rho is spacelike iff F > |h + d ln rho|^2", ok)


# --------------------------------------------------------------------------
# 10.  Static spherical black holes
# --------------------------------------------------------------------------
def check_static():
    ok = True
    for _ in range(12):
        c = [rat() for _ in range(4)]

        def f_of(r):
            return c[0] + c[1] * r + c[2] * r * r + c[3] * r * r * r

        def metric(X):
            v, r, x, y = X
            s = 1 + x * x + y * y
            G = [[Jet.const(0, 4) for _ in range(4)] for _ in range(4)]
            G[0][0] = -f_of(r)
            G[0][1] = G[1][0] = Jet.const(1, 4)
            G[2][2] = G[3][3] = 4 * r * r / (s * s)
            return G
        r = F(RNG.randint(1, 9), RNG.randint(1, 5))
        x = [rat(), r, rat(), rat()]
        g, gi, Gam, Ric = geometry(metric, x)
        f, f1, f2 = f_of(r), c[1] + 2 * c[2] * r + 3 * c[3] * r * r, 2 * c[2] + 6 * c[3] * r
        # Ric restricted to the (v,r) plane is -(r^2 f')'/(2 r^2) times the metric
        fac = -(2 * r * f1 + r * r * f2) / (2 * r * r)
        ok &= all(Ric[i][j] == fac * g[i][j] for i in range(2) for j in range(2))
    report("10 static spherical metric: Ric = -(r^2 f')'/(2r^2) g on the (t,r) plane", ok, "12 exact points")


def check_extremal_sds():
    """f = 1 - (2/n)(r0/r)^(n-2) - r^2/ell^2 with r0^2 = (n-2) ell^2/n, metric -f dv^2 + 2 dv dr + r^2 g_{S^{n-1}}:
    vacuum with Ric = (n/ell^2) g; f < 0 except for a double zero at r0 (cold horizon);
    (A/W)^2 = n^2 R^(2n-2) (-f(R)) / (R^n - r0^n)^2 <= (n/ell)^2, with limit (n/ell)^2 as R -> infinity."""
    ok = cold = ratio = True
    for n in (3, 4, 5):
        for _ in range(3):
            r0 = F(RNG.randint(1, 9), RNG.randint(1, 5))
            ell2 = F(n, n - 2) * r0 * r0

            def f_of(r, n=n, r0=r0, ell2=ell2):
                t = F(1)
                for _ in range(n - 2):
                    t = t * (r0 / r)
                return 1 - F(2, n) * t - r * r / ell2

            def metric(X, n=n, f_of=f_of):
                N = n + 1
                G = [[Jet.const(0, N) for _ in range(N)] for _ in range(N)]
                G[0][0] = -f_of(X[1])
                G[0][1] = G[1][0] = Jet.const(1, N)
                b = X[1] * X[1] * sphere_block(X, range(2, N), F(1))
                for i in range(2, N):
                    G[i][i] = b
                return G
            for r in (r0 * F(RNG.randint(1, 9), 10), r0 * (1 + F(RNG.randint(1, 9), 3)), r0):
                x = [rat(), r] + [rat() for _ in range(n - 1)]
                g, gi, Gam, Ric = geometry(metric, x)
                ok &= all(Ric[i][j] == n * g[i][j] / ell2 for i in range(n + 1) for j in range(n + 1))
                if r == r0:                                          # null, d_v geodesic: kappa = 0
                    cold &= g[0][0] == 0 and all(Gam[0][0][k] == 0 for k in range(n + 1))
                else:                                                # d_v spacelike on both sides
                    cold &= f_of(r) < 0
            for k in range(1, 40):
                R = r0 * (1 + F(k * k, 7))
                q = R ** (2 * n - 2) * (-f_of(R)) * ell2 / (R ** n - r0 ** n) ** 2      # (A/W)^2 / (n/ell)^2
                ratio &= 0 < q < 1
            R = r0 * 1000
            q = R ** (2 * n - 2) * (-f_of(R)) * ell2 / (R ** n - r0 ** n) ** 2
            ratio &= 1 - F(1, 100000) < q < 1
    report("10b extremal Schwarzschild-de Sitter, n = 3,4,5: Ric = (n/ell^2) g", ok, "27 exact points")
    report("10c same: {r = r0} is null with kappa = 0, and f < 0 off it", cold)
    report("10d same: A/W < n/ell, and A/W -> n/ell for large slices (Theorem D(a) is sharp)", ratio)


# --------------------------------------------------------------------------
# 11.  Area density and reverse Cauchy-Schwarz
# --------------------------------------------------------------------------
def check_area_density():
    ok = ok2 = True
    cnt = 0
    while cnt < 60:
        N = RNG.choice((2, 3, 4))
        # random Lorentz metric g = M^T eta M with d_tau (index 0) timelike
        M = [[rat() for _ in range(N)] for _ in range(N)]
        if det(M) == 0:
            continue
        eta = [[(F(-1) if i == 0 else F(1)) if i == j else F(0) for j in range(N)] for i in range(N)]
        g = [[sum(M[a][i] * eta[a][b] * M[b][j] for a in range(N) for b in range(N)) for j in range(N)] for i in range(N)]
        if g[0][0] >= 0:
            continue
        gi = inverse(g)
        du = [F(RNG.randint(-4, 4), RNG.randint(3, 12)) for _ in range(N - 1)]
        xi = [F(1)] + [-t for t in du]                               # d tau - du
        q = quad(gi, xi)
        basis = [[du[i]] + [F(int(j == i)) for j in range(N - 1)] for i in range(N - 1)]
        ind = [[quad(g, basis[i], basis[j]) for j in range(N - 1)] for i in range(N - 1)]
        ok &= det(ind) == det(g) * q                                 # hence alpha = w sqrt(-g^{-1}(xi,xi))
        if q > 0:
            continue
        cnt += 1
        # reverse Cauchy-Schwarz: xi(Y)^2 >= g(Y,Y) g^{-1}(xi,xi) for timelike Y with xi(Y) > 0
        Y = [rat() for _ in range(N)]
        if quad(g, Y) < 0:
            s = sum(a * b for a, b in zip(xi, Y))
            ok2 &= s * s >= quad(g, Y) * q and s != 0
    report("11 det(induced metric on a graph) = det(g) * g^{-1}(dtau-du, dtau-du)", ok)
    report("11b reverse Cauchy-Schwarz for causal covectors", ok2)


# --------------------------------------------------------------------------
# 12.  Matter models obeying the strong energy condition
# --------------------------------------------------------------------------
def check_matter():
    ok = True
    for n in range(2, 7):                                            # n = space dimension, N = n+1
        N = n + 1
        eta = [F(-1)] + [F(1)] * n
        for _ in range(30):
            Fm = [[F(0)] * N for _ in range(N)]
            for i in range(N):
                for j in range(i + 1, N):
                    Fm[i][j] = rat()
                    Fm[j][i] = -Fm[i][j]
            # Ric_ab  ~  F_ac F_b^c - g_ab F^2 / (2(n-1));  X = e_0
            FF = sum(eta[c] * Fm[0][c] * Fm[0][c] for c in range(N))
            F2 = sum(eta[a] * eta[b] * Fm[a][b] ** 2 for a in range(N) for b in range(N))
            ric00 = FF + F2 / (2 * (n - 1))
            E2 = sum(Fm[0][i] ** 2 for i in range(1, N))
            B2 = sum(Fm[i][j] ** 2 for i in range(1, N) for j in range(i + 1, N))
            ok &= ric00 == F(n - 2, n - 1) * E2 + F(1, n - 1) * B2 and ric00 >= 0
    report("12 Maxwell/Yang-Mills fields: Ric(X,X) ~ (n-2)/(n-1) E^2 + B^2/(n-1) >= 0", ok, "n = 2..6")
    ok = True
    for n in range(2, 7):
        for _ in range(40):
            rho, p = rat(-3, 5), rat(-3, 5)
            # T = (rho+p) u u + p g, Ric = T - tr(T)/(n-1) g ; Ric(u,u) and Ric(X,X) for rapidity (ch, sh)
            tr = -rho + n * p
            t = F(RNG.randint(-8, 8), 9)
            ch, sh = (1 + t * t) / (1 - t * t), 2 * t / (1 - t * t)
            val = (rho + p) * ch * ch - p + tr / (n - 1)
            ok &= val == (rho + p) * sh * sh + F(1, n - 1) * ((n - 2) * rho + n * p)
    report("12b perfect fluid: SEC iff rho+p >= 0 and (n-2)rho + n p >= 0", ok)


# --------------------------------------------------------------------------
# 13.  Comparison function with dark energy
# --------------------------------------------------------------------------
def check_comparison():
    ok = True
    for _ in range(100):
        n = RNG.randint(1, 9)
        m = F(RNG.randint(1, 9), RNG.randint(1, 9))                  # m = sqrt(n Lam0)
        C = 1 + F(RNG.randint(1, 9), RNG.randint(1, 9))              # C = coth(m(L-s)/n) > 1
        # C' = (m/n)(C^2-1) in s;  phi = -m C must solve phi' = -phi^2/n + Lam0, Lam0 = m^2/n
        dC = (m / n) * (C * C - 1)
        ok &= -m * dC == -(m * C) ** 2 / n + m * m / n
        # trace inequality tr(B^2) >= (tr B)^2/n
        B = [[F(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                B[i][j] = B[j][i] = rat()
        tr = sum(B[i][i] for i in range(n))
        tr2 = sum(B[i][j] ** 2 for i in range(n) for j in range(n))
        ok &= n * tr2 >= tr * tr
    report("13 Riccati comparison -m coth(m(L-s)/n) and trace inequality", ok)
    # vacuum with Lambda in n+1 dimensions: Ric = 2 Lam/(n-1) g ; n*Lam0 = (n/ell)^2 with ell^2 = n(n-1)/(2 Lam)
    ok = True
    for n in range(2, 12):
        Lam = F(RNG.randint(1, 9), RNG.randint(1, 9))
        ell2 = F(n * (n - 1)) / (2 * Lam)
        ok &= n * (2 * Lam / (n - 1)) == F(n * n) / ell2
    ok &= F(3) * F(2) / F(2) == 3                                    # n = 3: n*Lam0 = 3*Lam
    report("13b sqrt(n*Lam0) = n/ell for vacuum with positive cosmological constant", ok)


# --------------------------------------------------------------------------
# 14.  Dimension 2+1: what the null energy condition says
# --------------------------------------------------------------------------
def check_three_dim():
    """(a) -f dv^2 + 2 dv dr + rho^2 dth^2: with nu the unit normal of r = const (f < 0) and e = d_th/rho,
           Ric(nu +- e, nu +- e) = (f'' - f' rho'/rho)/2 = (rho/2) (f'/rho)'.
       (b) 2 dv (dr + r h + r^2 F dv/2) + gamma with one-dimensional Y, at r = 0:
           Ric(L,L)/(2 mu) -> -Ric(d_v,d_r) + Ric(e,e) = -F + div(h)/2  for L = -d_v + mu d_r + sqrt(2 mu) e."""
    ok = True
    done = 0
    while done < 12:
        cf, cr = [rat() for _ in range(4)], [rat() for _ in range(3)]

        def f_of(r):
            return cf[0] + cf[1] * r + cf[2] * r * r + cf[3] * r * r * r

        def rho_of(r):
            return cr[0] + cr[1] * r + cr[2] * r * r

        r = rat()
        f, f1, f2 = f_of(r), cf[1] + 2 * cf[2] * r + 3 * cf[3] * r * r, 2 * cf[2] + 6 * cf[3] * r
        p, p1 = rho_of(r), cr[1] + 2 * cr[2] * r
        if f >= 0 or p <= 0:
            continue
        done += 1

        def metric(X):
            G = [[Jet.const(0, 3) for _ in range(3)] for _ in range(3)]
            G[0][0] = -f_of(X[1])
            G[0][1] = G[1][0] = Jet.const(1, 3)
            G[2][2] = rho_of(X[1]) * rho_of(X[1])
            return G
        g, gi, Gam, Ric = geometry(metric, [rat(), r, rat()])
        N = [gi[a][1] for a in range(3)]                             # gradient of r: normal to r = const
        gN = quad(g, N)
        ok &= gN == f                                                # timelike, since f < 0
        ok &= sum(Ric[a][2] * N[a] for a in range(3)) == 0           # no cross term Ric(nu, e)
        ok &= quad(Ric, N) / (-gN) + Ric[2][2] / (p * p) == (f2 - f1 * p1 / p) / 2
    report("14 dimension 2+1: Ric(nu+e,nu+e) = (rho/2)(f'/rho)' for -f dv^2 + 2 dv dr + rho^2 dth^2", ok,
           "12 exact points")
    ok = True
    done = 0
    while done < 12:
        gm, h, FF = random_poly(1), random_poly(1), random_poly(1)

        def metric(X):
            v, r, y = X
            G = [[Jet.const(0, 3) for _ in range(3)] for _ in range(3)]
            G[0][1] = G[1][0] = Jet.const(1, 3)
            G[0][0] = r * r * FF([y])
            G[0][2] = G[2][0] = r * h([y])
            G[2][2] = gm([y])
            return G
        y = rat()
        Y = [Jet.var(0, [y])]
        gy, hy, Fy = gm(Y), h(Y), FF(Y)
        if gy.v <= 0:
            continue
        done += 1
        g, gi, Gam, Ric = geometry(metric, [rat(), F(0), y])
        div_h = (hy.d[0] - gy.d[0] / (2 * gy.v) * hy.v) / gy.v       # divergence on (Y, gamma)
        ok &= Ric[0][0] == 0 and Ric[0][2] == 0
        ok &= -Ric[0][1] + Ric[2][2] / gy.v == -Fy.v + div_h / 2
    report("14b dimension 2+1, near-horizon metric: -Ric(d_v,d_r) + Ric(e,e) = -F + div(h)/2 at r = 0", ok,
           "12 exact points")


# --------------------------------------------------------------------------
# 15.  Conformal form of the theorem and scalar-tensor gravity
# --------------------------------------------------------------------------
def random_metric(N):
    """random polynomial metric, close to diag(-60, 60, ..., 60) at points near the origin"""
    ent = [[None] * N for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            ent[i][j] = ent[j][i] = random_poly(N)

    def metric(X):
        return [[ent[i][j](X) + ((F(-60) if i == 0 else F(60)) if i == j else F(0)) for j in range(N)]
                for i in range(N)]
    return metric


def hessian(p, Gam, gi):
    """covariant Hessian and wave operator of the jet p"""
    R = range(len(p.d))
    hs = [[p.h[i][j] - sum(Gam[i][j][k] * p.d[k] for k in R) for j in R] for i in R]
    return hs, sum(gi[i][j] * hs[i][j] for i in R for j in R)


def check_conformal():
    ok = True
    for N in (2, 3, 3, 4, 4, 5):
        n = N - 1
        metric, base = random_metric(N), random_poly(N)

        def phi(X):
            return base(X) + 50

        def conf(X):
            p = phi(X)
            return [[e / (p * p) for e in row] for row in metric(X)]
        x = [F(RNG.randint(-3, 3), 7) for _ in range(N)]
        g, gi, Gam, Ric = geometry(metric, x)
        RicT = geometry(conf, x)[3]
        p = phi([Jet.var(i, x) for i in range(N)])
        hs, box = hessian(p, Gam, gi)
        fac = box / p.v - n * quad(gi, p.d) / (p.v * p.v)
        ok &= all(RicT[i][j] == Ric[i][j] + (n - 1) * hs[i][j] / p.v + fac * g[i][j]
                  for i in range(N) for j in range(N))
    report("15 Ric(phi^-2 g) = Ric + (n-1) Hess(phi)/phi + (box(phi)/phi - n|dphi|^2/phi^2) g", ok,
           "random metrics, n+1 = 2..5")

    # kappa = 0 is conformally invariant: V~ = phi^2 V is geodesic for phi^-2 g if V is geodesic for g
    ok = True
    for m in (2, 3):
        N = m + 2
        cold, base = cold_metric(F(2, 3), F(7, 4), m), random_poly(N)

        def phi(X):
            return base(X) + 50

        def conf(X):
            p = phi(X)
            return [[e / (p * p) for e in row] for row in cold(X)]
        x = [rat(-1, 1), F(0)] + [rat(-1, 1) for _ in range(m)]
        Gam = geometry(conf, x)[2]
        p = phi([Jet.var(i, x) for i in range(N)])
        acc = [p.v ** 4 * Gam[0][0][k] + (p.v ** 2 * 2 * p.v * p.d[0] if k == 0 else 0) for k in range(N)]
        ok &= all(a == 0 for a in acc)
    report("15b kappa = 0 is conformally invariant (cold model times a random factor)", ok)

    # action F(Phi) R - Z(Phi)|dPhi|^2/2 in 3+1 dimensions, field equation E = 0 with
    # E = F Ric - Hess F - (box F) g/2 - Z dPhi^2/2.  Identity for every metric and every Phi:
    # Ric(F g) = (3F'^2/(2F^2) + Z/(2F)) dPhi^2 + E/F
    ok = True
    for _ in range(3):
        metric, base = random_metric(4), random_poly(4)
        c = [F(RNG.randint(90, 99)), rat(), rat()]
        Z = rat()

        def eff(X):
            t = base(X)
            return c[0] + c[1] * t + c[2] * t * t
        x = [F(RNG.randint(-3, 3), 7) for _ in range(4)]
        X = [Jet.var(i, x) for i in range(4)]
        Phi, Fj = base(X), eff(X)
        if Fj.v == 0:
            continue
        g, gi, Gam, Ric = geometry(metric, x)
        RicT = geometry(lambda Y: [[eff(Y) * e for e in row] for row in metric(Y)], x)[3]
        hs, box = hessian(Fj, Gam, gi)
        dF = c[1] + 2 * c[2] * Phi.v
        for i in range(4):
            for j in range(4):
                pp = Phi.d[i] * Phi.d[j]
                E = Fj.v * Ric[i][j] - hs[i][j] - box * g[i][j] / 2 - Z * pp / 2
                ok &= RicT[i][j] == (3 * dF * dF / (2 * Fj.v ** 2) + Z / (2 * Fj.v)) * pp + E / Fj.v
        # E = 0 is the trace-reversed form of F G = Hess F - g box F + Z (dPhi^2 - g|dPhi|^2/2)/2
        R0 = sum(gi[i][j] * Ric[i][j] for i in range(4) for j in range(4))
        P2 = quad(gi, Phi.d)
        J = [[Fj.v * (Ric[i][j] - R0 * g[i][j] / 2) - hs[i][j] + box * g[i][j]
              - Z * (Phi.d[i] * Phi.d[j] - g[i][j] * P2 / 2) / 2 for j in range(4)] for i in range(4)]
        tJ = sum(gi[i][j] * J[i][j] for i in range(4) for j in range(4))
        ok &= all(J[i][j] - tJ * g[i][j] / 2
                  == Fj.v * Ric[i][j] - hs[i][j] - box * g[i][j] / 2 - Z * Phi.d[i] * Phi.d[j] / 2
                  for i in range(4) for j in range(4))
    report("15c scalar-tensor gravity: Ric(F g) = (3F'^2/(2F^2) + Z/(2F)) dPhi^2 on solutions", ok)


def main():
    check_cold_model()
    check_nut()
    check_nut_maxwell()
    check_nut_bound()
    check_flat()
    check_stationary()
    check_static()
    check_extremal_sds()
    check_area_density()
    check_matter()
    check_comparison()
    check_three_dim()
    check_conformal()
    good = all(RESULTS)
    print(f"\n{sum(RESULTS)}/{len(RESULTS)} checks passed")
    print("ALL CHECKS PASSED" if good else "SOME CHECK FAILED")
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
