#!/usr/bin/env python3
"""Exact checks for the paper "Rotating dust stars do not exist in general relativity".

Usage: python3 verify_dust.py        (standard library only, one CPU core, below one second)

Equation numbers are those of the paper (rotating-dust-stars-2026.tex / .pdf).

  A. The Einstein tensor of the metric
         g = -e^{2U} dt^2 + rho^2 e^{-2U} (dphi + w dt)^2 + e^{2 al - 2U} (drho^2 + dz^2)            (2)
     is computed SYMBOLICALLY, as exact Laurent polynomials in the 2-jets of e^{2U}, e^{2 al}, w.  Lemma 2,
     i.e. (8)-(11), and (6) are verified as polynomial identities for arbitrary U, w, al, and so are the
     intermediate formulas in the proof of Lemma 2.
  B. The equation of motion (26) of circular dust.
  C. The electromagnetic stress tensor (19) and the algebra behind (22).
  D. The algebra behind (15), Lemma 4 with (17), the remark on the dimension, the Newtonian identities.
  E. Exact solutions, tested in rational arithmetic: van Stockum dust, Kerr, Kerr-Newman, extremally charged
     dust, and the disk (27).
  F. A floating-point illustration of Lemma 4 on Kerr (not used in any proof).
  G. Controls: deliberately wrong versions of the identities must be rejected.

NOT checked by this script: the analysis (global Weyl coordinates, superharmonicity across the axis, mean value
property, Rolle's theorem, behaviour at horizons and at infinity).  Those steps are proved in the paper.
"""
import math
import sys
import time
from fractions import Fraction as Fr

T0 = time.time()
RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name)


# ----------------------------------------------------------------------------------------------------------
# Exact Laurent polynomials: {exponent tuple: Fraction}
# ----------------------------------------------------------------------------------------------------------
class Ring:
    def __init__(self, names):
        self.names = list(names)
        self.n = len(self.names)
        self.idx = {s: i for i, s in enumerate(self.names)}

    def var(self, s):
        e = [0] * self.n
        e[self.idx[s]] = 1
        return LP(self, {tuple(e): Fr(1)})

    def const(self, c):
        c = Fr(c)
        return LP(self, {(0,) * self.n: c} if c else {})


class LP:
    __slots__ = ("R", "d")

    def __init__(self, R, d):
        self.R, self.d = R, d

    def _co(self, o):
        return o if isinstance(o, LP) else self.R.const(o)

    def __add__(self, o):
        o = self._co(o)
        d = dict(self.d)
        for k, v in o.d.items():
            s = d.get(k, 0) + v
            if s:
                d[k] = s
            else:
                d.pop(k, None)
        return LP(self.R, d)

    __radd__ = __add__

    def __neg__(self):
        return LP(self.R, {k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        o = self._co(o)
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(map(int.__add__, k1, k2))
                s = d.get(k, 0) + v1 * v2
                if s:
                    d[k] = s
                else:
                    d.pop(k, None)
        return LP(self.R, d)

    __rmul__ = __mul__

    def inv(self):
        if len(self.d) != 1:
            raise ZeroDivisionError("only monomials are inverted")
        (k, v), = self.d.items()
        return LP(self.R, {tuple(-e for e in k): 1 / v})

    def __truediv__(self, o):
        return self * self._co(o).inv()

    def __rtruediv__(self, o):
        return self._co(o) * self.inv()

    def __pow__(self, n):
        if n < 0:
            return self.inv() ** (-n)
        r = self.R.const(1)
        for _ in range(n):
            r = r * self
        return r

    def zero(self):
        return not self.d

    def partial(self, i):
        d = {}
        for k, v in self.d.items():
            if k[i]:
                e = list(k)
                e[i] -= 1
                d[tuple(e)] = v * k[i]
        return LP(self.R, d)

    def value(self, vals):
        s = Fr(0)
        for k, v in self.d.items():
            t = v
            for name, e in zip(self.R.names, k):
                if e:
                    t *= Fr(vals[name]) ** e
            s += t
        return s


# ----------------------------------------------------------------------------------------------------------
# A. Einstein tensor of the Weyl-Papapetrou metric
# ----------------------------------------------------------------------------------------------------------
# a = e^{2U}, c = e^{2 al}; suffix 1 = d/drho, 2 = d/dz
JETS = ["r", "a", "c", "w"] + [f + s for f in "acw" for s in ("1", "2", "11", "12", "22")] + ["v"]
R = Ring(JETS)
r, a, c, w, v = (R.var(s) for s in ("r", "a", "c", "w", "v"))
NEXT = {("r", 1): R.const(1), ("r", 2): R.const(0)}
for f in "acw":
    NEXT[(f, 1)], NEXT[(f, 2)] = R.var(f + "1"), R.var(f + "2")
    NEXT[(f + "1", 1)], NEXT[(f + "1", 2)] = R.var(f + "11"), R.var(f + "12")
    NEXT[(f + "2", 1)], NEXT[(f + "2", 2)] = R.var(f + "12"), R.var(f + "22")


def D(f, i):
    """Total derivative, i = 1 (rho) or 2 (z)."""
    out = R.const(0)
    for j, name in enumerate(R.names):
        p = f.partial(j)
        if not p.zero():
            out = out + p * NEXT[(name, i)]      # KeyError if a third derivative were needed
    return out


Z = R.const(0)
g = [[Z] * 4 for _ in range(4)]                  # coordinates (t, phi, rho, z)
gi = [[Z] * 4 for _ in range(4)]
g[0][0] = -a + r**2 * w**2 / a
g[0][1] = g[1][0] = r**2 * w / a
g[1][1] = r**2 / a
g[2][2] = g[3][3] = c / a
gi[0][0] = -1 / a
gi[0][1] = gi[1][0] = w / a
gi[1][1] = a / r**2 - w**2 / a
gi[2][2] = gi[3][3] = a / c


def dx(f, m):
    return D(f, m - 1) if m >= 2 else Z


def einstein():
    dg = [[[dx(g[i][j], k) for k in range(4)] for j in range(4)] for i in range(4)]
    low = [[[(dg[l][m][n] + dg[l][n][m] - dg[m][n][l]) * Fr(1, 2) for n in range(4)] for m in range(4)]
           for l in range(4)]
    Ga = [[[sum((gi[i][l] * low[l][m][n] for l in range(4)), Z) for n in range(4)] for m in range(4)]
          for i in range(4)]
    Ric = [[Z] * 4 for _ in range(4)]
    for m in range(4):
        for n in range(m, 4):
            s = Z
            for i in range(4):
                s = s + dx(Ga[i][m][n], i) - dx(Ga[i][m][i], n)
                for l in range(4):
                    s = s + Ga[i][i][l] * Ga[l][m][n] - Ga[i][n][l] * Ga[l][m][i]
            Ric[m][n] = Ric[n][m] = s
    scal = sum((gi[i][j] * Ric[i][j] for i in range(4) for j in range(4)), Z)
    return [[Ric[i][j] - g[i][j] * scal * Fr(1, 2) for j in range(4)] for i in range(4)], Ric, scal


print("A. Einstein tensor of the metric (2), symbolic in the 2-jets of e^{2U}, e^{2 al}, w")
ok = all((sum((g[i][k] * gi[k][j] for k in range(4)), Z) - (1 if i == j else 0)).zero()
         for i in range(4) for j in range(4))
check("inverse metric", ok)
G, Ric, scal = einstein()
U1, U2 = D(a, 1) / (2 * a), D(a, 2) / (2 * a)
al1, al2 = D(c, 1) / (2 * c), D(c, 2) / (2 * c)
B1, B2 = r * D(w, 1) / (2 * a), r * D(w, 2) / (2 * a)
gradU2, gradB2 = U1 * U1 + U2 * U2, B1 * B1 + B2 * B2
lapU3 = D(U1, 1) + D(U2, 2) + U1 / r
lapal = D(al1, 1) + D(al2, 2)
kap2 = c / a                                                     # e^{2 al - 2U}
G_ee = (G[0][0] - 2 * w * G[0][1] + w * w * G[1][1]) / a         # G(e_0, e_0) = 8 pi E
G_ss = G[1][1] * a / r**2                                        # G(e_3, e_3) = 8 pi S
G_es = (G[0][1] - w * G[1][1]) / r                               # G(e_0, e_3)
check("block form: G_{t rho} = G_{t z} = G_{phi rho} = G_{phi z} = 0",
      all(G[i][j].zero() for i in (0, 1) for j in (2, 3)))
check("Lemma 2: G_{rho rho} + G_{zz} = 0 identically", (G[2][2] + G[3][3]).zero())
id_a = (G[2][2] - G[3][3]) * Fr(1, 2) - (al1 / r - (U1 * U1 - U2 * U2 - B1 * B1 + B2 * B2))
id_b = G[2][3] - (al2 / r - 2 * (U1 * U2 - B1 * B2))
check("(8)  (G_{rho rho} - G_{zz})/2 = al_rho/rho - (U_rho^2 - U_z^2 - B_rho^2 + B_z^2)", id_a.zero())
check("(9)  G_{rho z} = al_z/rho - 2 (U_rho U_z - B_rho B_z)", id_b.zero())
id_c = kap2 * G_ss - (lapal + gradU2 - 3 * gradB2)
check("(10) kappa^2 G(e3,e3) = Lap al + |dU|^2 - 3 |B|^2", id_c.zero())
id_d = kap2 * (G_ee + G_ss) * Fr(1, 2) - (lapU3 - 2 * gradB2)
check("(11) kappa^2 [G(e0,e0) + G(e3,e3)]/2 = Lap_3 U - 2 |B|^2", id_d.zero())

# Harmonicity of W = sqrt(-det gamma): the same computation for a general W(rho, z) in isothermal coordinates.
RW = Ring(["W", "a", "c", "w"] + [f + s for f in "Wacw" for s in ("1", "2", "11", "12", "22")])
NW = {}
for f in "Wacw":
    NW[(f, 1)], NW[(f, 2)] = RW.var(f + "1"), RW.var(f + "2")
    NW[(f + "1", 1)], NW[(f + "1", 2)] = RW.var(f + "11"), RW.var(f + "12")
    NW[(f + "2", 1)], NW[(f + "2", 2)] = RW.var(f + "12"), RW.var(f + "22")
save = (R, NEXT, Z, g, gi)
W_, aW, cW, wW = (RW.var(s) for s in ("W", "a", "c", "w"))
R, NEXT, Z = RW, NW, RW.const(0)
g = [[-aW + W_**2 * wW**2 / aW, W_**2 * wW / aW, Z, Z], [W_**2 * wW / aW, W_**2 / aW, Z, Z],
     [Z, Z, cW / aW, Z], [Z, Z, Z, cW / aW]]
gi = [[-1 / aW, wW / aW, Z, Z], [wW / aW, aW / W_**2 - wW**2 / aW, Z, Z],
      [Z, Z, aW / cW, Z], [Z, Z, Z, aW / cW]]
GW, RicW, _ = einstein()
lapW = RW.var("W11") + RW.var("W22")
check("(6)  general W: tr_h G = (Lap_h W)/W = -gamma^{AB} R_{AB}",
      (GW[2][2] + GW[3][3] - lapW / W_).zero()
      and (sum((gi[i][j] * RicW[i][j] for i in (0, 1) for j in (0, 1)), Z) + lapW / W_ * aW / cW).zero())
R, NEXT, Z, g, gi = save

# intermediate formulas in the proof of Lemma 2
gam = [[g[0][0], g[0][1]], [g[0][1], g[1][1]]]
gamI = [[gi[0][0], gi[0][1]], [gi[0][1], gi[1][1]]]
Mi = [[[sum((gamI[p][s] * D(gam[s][q], k) for s in (0, 1)), Z) for q in (0, 1)] for p in (0, 1)] for k in (1, 2)]


def tr2(P_, Q_):
    return sum((P_[p][q] * Q_[q][p] for p in (0, 1) for q in (0, 1)), Z)


check("proof of Lemma 2: tr(gamma^{-1} d gamma)^2 / 4, real and imaginary part",
      ((tr2(Mi[0], Mi[0]) - tr2(Mi[1], Mi[1])) * Fr(1, 4)
       - (r**-2 - 2 * U1 / r + 2 * (U1 * U1 - U2 * U2) - 2 * (B1 * B1 - B2 * B2))).zero()
      and (tr2(Mi[0], Mi[1]) * Fr(1, 2) - (-2 * U2 / r + 4 * U1 * U2 - 4 * B1 * B2)).zero())
save = (g, gi)
g = [[-R.const(1), Z, Z, Z], [Z, r**2 / a, Z, Z], [Z, Z, c / a, Z], [Z, Z, Z, c / a]]
gi = [[-R.const(1), Z, Z, Z], [Z, a / r**2, Z, Z], [Z, Z, a / c, Z], [Z, Z, Z, a / c]]
_, _, Rslice = einstein()                                        # scalar curvature of the slice t = const
g, gi = save
check("proof of Lemma 2: kappa^2 R_slice = -2 Lap al + 4 Lap_3 U - 2 |dU|^2",
      (kap2 * Rslice - (-2 * lapal + 4 * lapU3 - 2 * gradU2)).zero())
check("proof of Lemma 2: Hamiltonian constraint R_slice - |K|^2 = 2 G(e0,e0) with |K|^2 = 2 |B|^2/kappa^2",
      (Rslice - 2 * gradB2 / kap2 - 2 * G_ee).zero())

# ----------------------------------------------------------------------------------------------------------
print("B. Force balance of circular dust")
uu = {(0, 0): 1 / a, (0, 1): (-w + v * a / r) / a, (1, 1): (-w + v * a / r) * (-w + v * a / r) / a}
for i, (Ui, Bi, lr) in enumerate(((U1, B1, 1 / r), (U2, B2, Z)), start=1):
    lhs = -(uu[(0, 0)] * D(g[0][0], i) + 2 * uu[(0, 1)] * D(g[0][1], i) + uu[(1, 1)] * D(g[1][1], i)) * Fr(1, 2)
    rhs = (1 + v * v) * Ui - v * v * lr - 2 * v * Bi
    check("(26) -u^A u^B d_%s gamma_AB / (2 Gamma^2) = (1+v^2) dU - v^2 dln(rho) - 2 v B" % ("rho" if i == 1 else "z"),
          (lhs - rhs).zero())

# ----------------------------------------------------------------------------------------------------------
print("C. Electromagnetic stress of a circular field, F(e_i,e_0) = E_i, F(e_i,e_3) = H_i")
Q = Ring(["E1", "E2", "b1", "b2"])
E1, E2, b1, b2 = (Q.var(s) for s in Q.names)
q0 = Q.const(0)
F = [[q0] * 4 for _ in range(4)]
for i, (e, b) in enumerate(((E1, b1), (E2, b2)), start=1):
    F[i][0], F[0][i], F[i][3], F[3][i] = e, -e, b, -b
eta = [-1, 1, 1, 1]
F2 = sum((F[i][j] * F[i][j] * (eta[i] * eta[j]) for i in range(4) for j in range(4)), q0)
T4pi = [[sum((F[i][k] * F[j][k] * eta[k] for k in range(4)), q0) - (F2 * Fr(eta[i], 4) if i == j else 0)
         for j in range(4)] for i in range(4)]                   # 4 pi T_ab
EE, bb = E1 * E1 + E2 * E2, b1 * b1 + b2 * b2
check("(19) meridional trace T_11 + T_22 = 0", (T4pi[1][1] + T4pi[2][2]).zero())
check("circular: T_{i0} = T_{i3} = 0", all(T4pi[i][j].zero() for i in (1, 2) for j in (0, 3)))
check("(19) 8 pi T_33 = 8 pi T_00 = |E|^2 + |H|^2",
      (2 * T4pi[3][3] - EE - bb).zero() and (2 * T4pi[0][0] - EE - bb).zero())
re_, im_ = b1 * b1 - b2 * b2 - E1 * E1 + E2 * E2, -2 * (b1 * b2 - E1 * E2)      # beta^2 - eps^2
check("(19) 4 pi (T_11 - T_22 - 2 i T_12) = H^2 - E^2 (complex squares)",
      (T4pi[1][1] - T4pi[2][2] - re_).zero() and (-2 * T4pi[1][2] - im_).zero())
check("(22) (|E|^2+|H|^2)^2 - |H^2-E^2|^2 = 4 (E.H)^2 >= 0",
      ((EE + bb) ** 2 - re_ * re_ - im_ * im_ - 4 * (E1 * b1 + E2 * b2) ** 2).zero())

# ----------------------------------------------------------------------------------------------------------
print("D. Algebra of (15), of Lemma 4, and of the Newtonian remark")
P = Ring(["u1", "u2", "k1", "k2"])
u1, u2, k1, k2 = (P.var(s) for s in P.names)
lhs = (u1 * u1 - u2 * u2 - k1 * k1 + k2 * k2) ** 2 + 4 * (u1 * u2 - k1 * k2) ** 2
check("(15) |U^2 - B^2|^2 - (|dU|^2 - |B|^2)^2 = 4 (dU x B)^2 >= 0 (complex squares)",
      (lhs - (u1 * u1 + u2 * u2 - k1 * k1 - k2 * k2) ** 2 - 4 * (u1 * k2 - u2 * k1) ** 2).zero())
L = Ring(["r", "G", "G1", "G2", "G11", "G22"])
lr, lG, lG1, lG2, lG11, lG22 = (L.var(s) for s in L.names)
A = lr**2 * lG**2                                                # A = -al = rho^2 G^2
A1 = 2 * lr * lG**2 + 2 * lr**2 * lG * lG1
A2 = 2 * lr**2 * lG * lG2
A11 = 2 * lG**2 + 8 * lr * lG * lG1 + 2 * lr**2 * (lG1**2 + lG * lG11)
A22 = 2 * lr**2 * (lG2**2 + lG * lG22)


def lap5(dim):
    """radial Laplacian on R^{dim} x R"""
    return lG11 + (dim - 1) * lG1 / lr + lG22


rhs5 = A11 + A22 + A1 / lr - (A1 * A1 + A2 * A2) / (2 * A) - 2 * A / lr**2
check("(17) 2 rho^2 G Lap_5 G = Lap A + A_rho/rho - |dA|^2/(2A) - 2A/rho^2", (2 * lr**2 * lG * lap5(4) - rhs5).zero())
M = Ring(["X", "A", "r"])
mX, mA, mr = (M.var(s) for s in M.names)
check("(17) AM-GM: X^2/(2A) + 2A/rho^2 - 2X/rho = (rho X - 2A)^2/(2 A rho^2)",
      (mX**2 / (2 * mA) + 2 * mA / mr**2 - 2 * mX / mr - (mr * mX - 2 * mA) ** 2 / (2 * mA * mr**2)).zero())
ok = all((2 * lr**2 * lG * lap5(k + 1) - (A11 + A22 + (k - 2) * A1 / lr - (A1 * A1 + A2 * A2) / (2 * A)
                                         - 2 * (k - 2) * A / lr**2)).zero() for k in range(0, 9))
Ks = Ring(["k", "s"])
kk_, ss_ = Ks.var("k"), Ks.var("s")
ok = ok and ((kk_ - 1) * ss_ - ss_**2 * Fr(1, 2) - 2 * (kk_ - 2)
             - ((kk_ - 3) ** 2 - (ss_ - kk_ + 1) ** 2) * Fr(1, 2)).zero()
check("remark on the dimension: identity for k = 0..8, and maximum (k-3)^2/2 of the quadratic in s", ok)
NW_ = Ring(["r", "Ur", "Uz", "Urr", "Urz", "Uzz"])
nr, nUr, nUz, nUrr, nUrz, nUzz = (NW_.var(s) for s in NW_.names)
lap3N = nUrr + nUzz + nUr / nr
al_r_z = 2 * nr * (nUr * nUrz - nUz * nUzz)                      # d_z of al_rho = rho (U_rho^2 - U_z^2)
al_z_r = 2 * nUr * nUz + 2 * nr * (nUrr * nUz + nUr * nUrz)      # d_rho of al_z = 2 rho U_rho U_z
lapalN = (nUr**2 - nUz**2) + 2 * nr * (nUr * nUrr - nUz * nUrz) + 2 * nr * (nUrz * nUz + nUr * nUzz)
check("Newtonian: curl = -2 rho U_z Lap_3 U, Lap al = -|dU|^2 + 2 rho U_rho Lap_3 U",
      (al_r_z - al_z_r + 2 * nr * nUz * lap3N).zero()
      and (lapalN + nUr**2 + nUz**2 - 2 * nr * nUr * lap3N).zero())

# ----------------------------------------------------------------------------------------------------------
print("E. Exact solutions")
# van Stockum: U = -ln(1-k^2 r^2)/2, w = k/(1-k^2 r^2), al = (-k^2 r^2 - ln(1-k^2 r^2))/2.
# e^{2al} is transcendental, but G(e_a, e_b) scales like 1/e^{2al}, so c = 1 may be used at the chosen point if
# only the derivatives of al are the true ones: the value found is e^{2al} * 8 pi mu.  The known density
# 8 pi mu = 4 k^2 exp(k^2 r^2) then gives the expected value 4 k^2/(1 - k^2 r^2).
good = True
for num, den, kk in ((1, 3, 1), (2, 5, 1), (3, 7, 2), (1, 9, 5), (4, 5, 1), (7, 11, Fr(3, 2))):
    x, k = Fr(num, den), Fr(kk)
    q = 1 - k * k * x * x
    qp, qpp = -2 * k * k * x, -2 * k * k
    ga = 1 / q
    ga1, ga11 = -qp / q**2, -qpp / q**2 + 2 * qp**2 / q**3
    A_1 = -k * k * x - qp / (2 * q)
    A_11 = -k * k - (qpp * q - qp**2) / (2 * q**2)
    val = dict.fromkeys(JETS, Fr(0))
    val.update(r=x, a=ga, c=Fr(1), w=k * ga, a1=ga1, a11=ga11, w1=k * ga1, w11=k * ga11,
               c1=2 * A_1, c11=2 * A_11 + 4 * A_1**2)
    e8, s8, j8 = G_ee.value(val), G_ss.value(val), G_es.value(val)
    mer = [G[2][2].value(val), G[3][3].value(val), G[2][3].value(val)]
    dens = (e8 - s8)                                             # 8 pi mu (dust: E = mu Gam^2, S = mu Gam^2 v^2)
    good &= mer == [0, 0, 0] and e8 * s8 == j8**2 and dens > 0 and s8 / e8 == (k * x) ** 2
    good &= dens == 4 * k * k / q
    good &= A_1 > 0                                              # al > 0 off the axis: not asymptotically flat
    lhs15 = lapal.value(val) + abs(al1.value(val)) / x           # (15) with hoop stress S > 0
    good &= lhs15 >= 2 * gradB2.value(val) + (kap2 * G_ss).value(val) > 0
check("van Stockum: dust with v = k rho, positive density, no meridional stress, al > 0, and (15) holds", good)


def kerr_jets(m, s, rr, y):
    """2-jets in (r, y = cos theta) of the building blocks of Kerr, exact."""
    Dl = rr * rr - 2 * m * rr + s * s
    sg = m * m - s * s
    J = {}
    J["Dl"] = (Dl, 2 * (rr - m), 0, 2, 0)
    J["Sg"] = (rr * rr + s * s * y * y, 2 * rr, 2 * s * s * y, 2, 2 * s * s)
    H = rr * rr + s * s
    J["Aa"] = (H * H - Dl * s * s * (1 - y * y), 4 * rr * H - 2 * (rr - m) * s * s * (1 - y * y),
               2 * Dl * s * s * y, 4 * H + 8 * rr * rr - 2 * s * s * (1 - y * y), 2 * Dl * s * s)
    J["Dd"] = ((rr - m) ** 2 - sg * y * y, 2 * (rr - m), -2 * sg * y, 2, -2 * sg)
    return J


def dlog(j):
    f, fr, fy, frr, fyy = j
    return (fr / f, fy / f, (frr * f - fr * fr) / (f * f), (fyy * f - fy * fy) / (f * f))


def kerr_data(m, s, rr, y):
    J = kerr_jets(m, s, rr, y)
    lD, lS, lA, lDd = (dlog(J[k]) for k in ("Dl", "Sg", "Aa", "Dd"))
    # e^{2U} = Dl Sg / Aa ; e^{2al} = Dl Sg^2 / (Dd Aa) ; w = -2 m s r / Aa
    U = [(p + q - t) / 2 for p, q, t in zip(lD, lS, lA)]
    al = [(p + 2 * q - t - e) / 2 for p, q, t, e in zip(lD, lS, lA, lDd)]
    Aa = J["Aa"][0]
    wr = -2 * m * s / Aa + 2 * m * s * rr * J["Aa"][1] / Aa**2
    wy = 2 * m * s * rr * J["Aa"][2] / Aa**2
    Dl, Dd = J["Dl"][0], J["Dd"][0]

    def dot(p, q):
        return (Dl * p[0] * q[0] + (1 - y * y) * p[1] * q[1]) / Dd

    lap_al = (Dl * al[2] + (rr - m) * al[0] + (1 - y * y) * al[3] - y * al[1]) / Dd
    rho2 = Dl * (1 - y * y)
    e2U = Dl * J["Sg"][0] / Aa
    fac = rho2 / (4 * e2U * e2U)                                 # |B|^2 = fac |dw|^2
    e2al = Dl * J["Sg"][0] ** 2 / (Dd * Aa)
    drho2 = (2 * (rr - m) * (1 - y * y), -2 * y * Dl)            # gradient of rho^2
    return U, al, (wr, wy), dot, lap_al, rho2, fac, e2al, drho2


good = True
npts = 0
for m, s in ((1, 0), (1, Fr(1, 3)), (1, Fr(4, 5)), (2, Fr(3, 2)), (1, Fr(99, 100))):
    m, s = Fr(m), Fr(s)
    for rr in (2 * m + Fr(1, 7), 3 * m, Fr(17, 5) * m, 9 * m):
        for y in (Fr(-9, 10), Fr(-1, 3), Fr(0), Fr(2, 7), Fr(5, 6)):
            U, al, dw, dot, lap_al, rho2, fac, e2al, _ = kerr_data(m, s, rr, y)
            uU, bB, uB2 = dot(U, U), fac * dot(dw, dw), fac * dot(U, dw) ** 2
            good &= lap_al == -uU + 3 * bB
            good &= dot(al, al) / rho2 == (uU + bB) ** 2 - 4 * uB2
            good &= e2al < 1
            npts += 1
check("Kerr: (14), modulus of (13), and al < 0, exact at %d points" % npts, good)
good = True
for m, s, rr in ((1, 0, 3), (1, Fr(1, 2), 3), (1, Fr(9, 10), Fr(5, 2)), (3, 2, 7), (1, Fr(1, 5), 40)):
    m, s, rr = Fr(m), Fr(s), Fr(rr)
    Dl, H, sg = rr * rr - 2 * m * rr + s * s, rr * rr + s * s, m * m - s * s
    al_s = (-2 * s * s / H - sg / Dl + Dl * s * s / H**2) / 2    # d al / d(sin^2 theta) at the axis
    Uz = (rr - m) / Dl - rr / H                                  # z = r - m on the axis
    good &= -al_s / Dl == Uz**2 / 2
check("Kerr: (18), lim (-al)/rho^2 = U_z^2/2 on the axis, exact", good)


def jmul(p, q):
    """product of 2-jets (f, f_1, f_2, f_11, f_22)"""
    return (p[0] * q[0], p[1] * q[0] + p[0] * q[1], p[2] * q[0] + p[0] * q[2],
            p[3] * q[0] + 2 * p[1] * q[1] + p[0] * q[3], p[4] * q[0] + 2 * p[2] * q[2] + p[0] * q[4])


def jinv(p):
    f = p[0]
    return (1 / f, -p[1] / f**2, -p[2] / f**2, -p[3] / f**2 + 2 * p[1]**2 / f**3, -p[4] / f**2 + 2 * p[2]**2 / f**3)


def kerr_newman(m, s, q, rr, y, sE=-1, sH=1):
    """Checks (20) (real and imaginary part), (21) and (11) for Kerr-Newman at (r, y = cos theta).

    A_t = -q r/Sg, A_phi = q s r (1-y^2)/Sg;  kappa E_i = e^{-U} (d_i A_t - w d_i A_phi),
    kappa H_i = e^{U} rho^{-1} d_i A_phi (up to a common sign).  Quadratic expressions are rational."""
    o = Fr(0)
    Dl = (rr * rr - 2 * m * rr + s * s + q * q, 2 * (rr - m), o, Fr(2), o)
    Sg = (rr * rr + s * s * y * y, 2 * rr, 2 * s * s * y, Fr(2), 2 * s * s)
    H = (rr * rr + s * s, 2 * rr, o, Fr(2), o)
    s2 = (1 - y * y, o, -2 * y, o, Fr(-2))
    HH, DS = jmul(H, H), jmul(Dl, s2)
    Aa = tuple(HH[i] - s * s * DS[i] for i in range(5))
    sg = m * m - s * s - q * q
    Dd = ((rr - m) ** 2 - sg * y * y, 2 * (rr - m), -2 * sg * y, Fr(2), -2 * sg)
    lD, lS, lA, lDd = (dlog(j) for j in (Dl, Sg, Aa, Dd))
    U = [(p + b - k) / 2 for p, b, k in zip(lD, lS, lA)]
    al = [(p + 2 * b - k - e) / 2 for p, b, k, e in zip(lD, lS, lA, lDd)]
    w = jmul((-s * (2 * m * rr - q * q), -2 * m * s, o, o, o), jinv(Aa))
    At = jmul((-q * rr, -q, o, o, o), jinv(Sg))
    Ap = jmul(jmul((q * s * rr, q * s, o, o, o), s2), jinv(Sg))
    e2U, rho2 = Dl[0] * Sg[0] / Aa[0], Dl[0] * s2[0]
    vec = [(1, Fr(1), (U[0], U[1])), (-1, rho2 / (4 * e2U**2), (w[1], w[2])),
           (sE, 1 / e2U, (At[1] - w[0] * Ap[1], At[2] - w[0] * Ap[2])), (sH, e2U / rho2, (Ap[1], Ap[2]))]
    n = [f * (Dl[0] * v_[0] ** 2 + s2[0] * v_[1] ** 2) / Dd[0] for _, f, v_ in vec]
    lap_al = (Dl[0] * al[2] + (rr - m) * al[0] + s2[0] * al[3] - y * al[1]) / Dd[0]
    lap_U = (Dl[0] * U[2] + 2 * (rr - m) * U[0] + s2[0] * U[3] - 2 * y * U[1]) / Dd[0]
    re_q = sum(sgn * f * (Dl[0] * v_[0] ** 2 - s2[0] * v_[1] ** 2) for sgn, f, v_ in vec)
    im_q = sum(sgn * f * v_[0] * v_[1] for sgn, f, v_ in vec)
    return ((rr - m) * al[0] + y * al[1] == re_q                                         # (20), real part
            and Dl[0] * al[0] * y - (rr - m) * s2[0] * al[1] == -2 * Dl[0] * s2[0] * im_q   # (20), imaginary part
            and lap_al == -n[0] + 3 * n[1] + n[2] + n[3]                                 # (21)
            and lap_U == 2 * n[1] + n[2] + n[3])                                         # (11)


KN = [(Fr(m), Fr(s), Fr(q), rr, y) for m, s, q in ((1, 0, Fr(1, 2)), (1, Fr(1, 3), Fr(2, 5)), (1, Fr(3, 5), Fr(3, 5)),
                                                   (2, 1, Fr(-3, 2)), (1, Fr(9, 10), Fr(1, 10)))
      for rr in (2 * Fr(m) + Fr(1, 7), 3 * Fr(m), Fr(17, 5) * m, 9 * Fr(m))
      for y in (Fr(-9, 10), Fr(-1, 3), Fr(0), Fr(2, 7), Fr(5, 6))]
check("Kerr-Newman: (20), (21) and (11) exact at %d points" % len(KN), all(kerr_newman(*pt) for pt in KN))
good = True
for m, s, q, rr, _ in KN:
    # on the axis: e^{2U} = Dl/H, U_z = (r-m)/Dl - r/H, E_2 = d_z A_t, H_1 = e^{2U} rho^{-1} d_rho A_phi
    Dl, H, sg = rr * rr - 2 * m * rr + s * s + q * q, rr * rr + s * s, m * m - s * s - q * q
    al_s = (-2 * s * s / H - sg / Dl + Dl * s * s / H**2) / 2    # d al / d(sin^2 theta), rho^2 = Dl sin^2 theta
    e2U = Dl / H
    Uz = (rr - m) / Dl - rr / H
    E2sq = (q * (rr * rr - s * s) / H**2) ** 2
    H1sq = (e2U * 2 * q * s * rr / (H * Dl)) ** 2
    good &= -al_s / Dl == (Uz**2 - (E2sq + H1sq) / e2U) / 2
check("Kerr-Newman: (23), lim (-al)/rho^2 = [U_z^2 - e^{-2U}(E_2^2 + H_1^2)]/2 on the axis, exact", good)

# the disk (27): U = -m/R, al = -m^2 rho^2/(2 R^4), R^2 = rho^2 + Zz^2 with Zz = |z| + a
good = True
for m, x, zz in ((1, Fr(1, 2), Fr(1, 3)), (Fr(3, 7), 2, 1), (Fr(1, 5), Fr(3, 2), 4), (2, 1, 3), (1, 5, Fr(1, 9))):
    m, x, zz = Fr(m), Fr(x), Fr(zz)
    o = Fr(0)
    R2j = (x * x + zz * zz, 2 * x, 2 * zz, Fr(2), Fr(2))
    R2i = jinv(R2j)
    R4i = jmul(R2i, R2i)
    alj = tuple(-m * m / 2 * e for e in jmul((x * x, 2 * x, o, Fr(2), o), R4i))
    R6 = R2j[0] ** 3
    good &= alj[1] / x == m * m * (x * x - zz * zz) / R6 and alj[2] / x == 2 * m * m * x * zz / R6        # (13)
    good &= alj[3] + alj[4] == -m * m * (x * x + zz * zz) / R6                                           # (14)
    good &= 2 * alj[2] == 4 * zz * m * m * x * x / R6                      # jump of al_z across the disk, Zz = a
    good &= -alj[0] / x**2 == m * m / 2 * R4i[0]                           # G = m/(sqrt 2 R^2)
    good &= R2i[3] + R2i[4] + 3 * R2i[1] / x == -2 * R4i[0]                # Lap_5 R^{-2} = -2 R^{-4} < 0
check("disk (27): (13), (14), jump of al_z, G = m/(sqrt2 R^2), Lap_5 R^{-2} = -2 R^{-4}, exact", good)

# extremally charged dust: e^{U} = 1/V, w = 0, al = 0
S = Ring(["r", "V", "V1", "V2", "V11", "V12", "V22"])
sr, V, V1, V2, V11, V12, V22 = (S.var(s) for s in S.names)


def subst(poly, images):
    out = S.const(0)
    for k, coef in poly.d.items():
        t = S.const(coef)
        for name, e in zip(poly.R.names, k):
            if e:
                im = images[name]
                if im.zero():
                    t = S.const(0)
                    break
                t = t * im**e
        out = out + t
    return out


im = {n: S.const(0) for n in JETS}
im.update(r=sr, a=V**-2, c=S.const(1), a1=-2 * V**-3 * V1, a2=-2 * V**-3 * V2,
          a11=6 * V**-4 * V1 * V1 - 2 * V**-3 * V11, a12=6 * V**-4 * V1 * V2 - 2 * V**-3 * V12,
          a22=6 * V**-4 * V2 * V2 - 2 * V**-3 * V22)
gee, gss, grr, grz = subst(G_ee, im), subst(G_ss, im), subst(G[2][2], im), subst(G[2][3], im)
lapV = V11 + V22 + V1 / sr
Esq = (V1 * V1 + V2 * V2) * V**-4                                # |E|^2, E = grad(1/V) up to sign
check("extremally charged dust (4): 8 pi (E - S) = -2 Lap V/V^3, 8 pi S = |E|^2, meridional stress electric",
      (gee - gss + 2 * lapV * V**-3).zero() and (gss - Esq).zero()
      and (grr - V**2 * (V2 * V2 - V1 * V1) * V**-4).zero() and (grz + 2 * V1 * V2 * V**-2).zero())

# ----------------------------------------------------------------------------------------------------------
print("F. Illustration on Kerr in floating point (not used in the proof)")
worst, cnt, amax = -1e99, 0, -1e99
for s in (0.0, 0.3, 0.7, 0.95, 0.999):
    rp = 1 + math.sqrt(1 - s * s)
    for i in range(1, 60):
        rr = rp + 0.02 * 1.13**i
        for jy in range(-29, 30):
            y = jy / 30.0
            U, al, dw, dot, lap_al, rho2, fac, e2al, drho2 = kerr_data(1.0, s, rr, y)
            Av = -0.5 * math.log(e2al)
            dA = (-al[0], -al[1])
            val = -lap_al + dot(dA, drho2) / (2 * rho2) - dot(dA, dA) / (2 * Av) - 2 * Av / rho2
            scale = abs(lap_al) + dot(dA, dA) / (2 * Av) + 2 * Av / rho2
            worst, cnt, amax = max(worst, val / scale), cnt + 1, max(amax, -Av)
check("Lap_5 [sqrt(-al)/rho] < 0 at %d points (largest relative value %.4f), max al = %.2e" % (cnt, worst, amax),
      worst < 0 and amax < 0)

# ----------------------------------------------------------------------------------------------------------
print("G. Controls: wrong statements must be rejected")
check("control: coefficient 2 instead of 3 in (10) is rejected",
      not (kap2 * G_ss - (lapal + gradU2 - 2 * gradB2)).zero())
check("control: + B_rho^2 - B_z^2 in (8) is rejected",
      not ((G[2][2] - G[3][3]) * Fr(1, 2) - (al1 / r - (U1 * U1 - U2 * U2 + B1 * B1 - B2 * B2))).zero())
check("control: Laplacian on R^4 or R^6 instead of R^5 in (17) is rejected",
      not (2 * lr**2 * lG * lap5(3) - rhs5).zero() and not (2 * lr**2 * lG * lap5(5) - rhs5).zero())
check("control: opposite sign of the frame-dragging force in (26) is rejected",
      not (-(uu[(0, 0)] * D(g[0][0], 1) + 2 * uu[(0, 1)] * D(g[0][1], 1) + uu[(1, 1)] * D(g[1][1], 1)) * Fr(1, 2)
           - ((1 + v * v) * U1 - v * v / r + 2 * v * B1)).zero())
check("control: 8 pi (E - S) = -Lap V / V^3 (wrong factor) is rejected", not (gee - gss + lapV * V**-3).zero())
check("control: wrong sign of the electric or of the magnetic term in (20) is rejected",
      not any(kerr_newman(*pt, sE=1) for pt in KN)
      and not all(kerr_newman(*pt, sH=-1) for pt in KN if pt[1] != 0))

print("-" * 78)
print("%d/%d checks passed in %.1f s" % (sum(RESULTS), len(RESULTS), time.time() - T0))
sys.exit(0 if all(RESULTS) else 1)
