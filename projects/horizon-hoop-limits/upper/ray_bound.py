"""Which triples (Z, X, Y) = (1/P, Q/P, y/P) can a ray have at its end?  (Section "One shortest path" of the paper)

A ray is a solution of J'' = -K J, J(0) = 0, J'(0) = 1 with K >= (v')^2 and J > 0 on (0, r].  At its end
    P = J/r,  Q = J',  y = l^2/(2 alpha),  l = e^{-v} J,  alpha = int e^{-2v} J dr.
The program proves the statements about explicit functions that the paper's lemmas on rays need:

  cone    (C1), for the lemma "cone barrier":  Gam' > 0 and F > 0 for w > 0, where Gam(w) is the bound for Y in terms of w = sqrt(1 - X)
  body    (C2), for the lemma "body barrier":  conditions (i) and (ii) for the function L(kappa, e), and k0(0) > 8/3
  list    (C3), for the lemma "finite list":   every ray has  Y/2 + nu X - k Z <= max of the same expression over the points of
                                   ray_points.json, for all nu >= nu0 = 0.08 and all k >= 0

Run:      python ray_bound.py
Control:  python ray_bound.py --control      raises L by 0.02; condition (i) must then fail.

Names: kappa, nu and k here are k, p and q in the paper, and the points of ray_points.json are the set V.

Not covered here: the proofs that these statements imply the lemmas.  They are in the paper.
"""
import json
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.spatial import ConvexHull

from intervals import Interval, Jet, grid, interval, jet, linear_upper_bound, lower_bound, quarters, sides

HERE = os.path.dirname(os.path.abspath(__file__))
BARRIER = json.load(open(os.path.join(HERE, "ray_barrier.json")))
POINTS = json.load(open(os.path.join(HERE, "ray_points.json")))
NU0, V = POINTS["nu0"], np.array(POINTS["points"])          # rows (Z, X, Y)
SQRT3 = interval(3.0).sqrt()


def require(statement, text):
    if not statement:
        raise SystemExit("NOT PROVED: " + text)
    print("proved: " + text, flush=True)


def cover(boxes, holds, limit=4_000_000):
    """Splits boxes until holds(boxes) is true for each of them.  Returns their number, or 0 if it gives up."""
    done = 0
    while len(boxes):
        ok = np.concatenate([holds(part) for part in np.array_split(boxes, len(boxes) // 50_000 + 1)])
        done, rest = done + int(ok.sum()), boxes[~ok]
        if done + 4 * len(rest) > limit or (len(rest) and (rest[:, 1] - rest[:, 0]).min() < 1e-9):
            return 0
        boxes = quarters(rest) if len(rest) else rest
    return done


# ---------------------------------------------------------------------------------------------------------------
# The cone barrier.  Gam = 1 + 2w/sqrt3 + w^2/D(w) for w <= w1, D a polynomial, and for w >= w1 the quadratic
# polynomial with the same value and slope at w1 and with w^2-coefficient h.  Needed:
#     F = 2 Gam Gam' (2 Gam - 2 + w^2) - (1 - w^2) w Gam'^2 - 4 w Gam^2 > 0   for w > 0.
# Polynomials have coefficients a + b sqrt3 with rational a, b, and all operations on them are exact.
# ---------------------------------------------------------------------------------------------------------------
class Root3:
    """a + b sqrt3 with rational a and b"""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, o):
        return Root3(self.a + o.a, self.b + o.b)

    def __mul__(self, o):
        return Root3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o):
        n = o.a**2 - 3 * o.b**2
        return self * Root3(o.a / n, -o.b / n)

    def enclosure(self):
        parts = [interval(float(x)) * Interval(1 - 2e-16, 1 + 2e-16) for x in (self.a, self.b)]
        return parts[0] + parts[1] * SQRT3


ZERO = Root3(0)


def polynomial(*coefficients):
    return [Root3(c) for c in coefficients]


def times(f, g):
    out = [ZERO] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = out[i + j] + a * b
    return out


def combine(*terms):
    """sum of number * polynomial"""
    out = [ZERO] * max(len(f) for _, f in terms)
    for number, f in terms:
        for i, a in enumerate(f):
            out[i] = out[i] + Root3(number) * a
    return out


def derivative(f):
    return [Root3(i) * a for i, a in enumerate(f)][1:]


def at(f, x):
    s = ZERO
    for a in reversed(f):
        s = s * Root3(x) + a
    return s


def enclose(f, x):
    s = interval(0.0)
    for a in reversed(f):
        s = s * x + a.enclosure()
    return s


W1, H = Fraction(BARRIER["cone"]["w1"]), Fraction(BARRIER["cone"]["slope_growth"])
D = polynomial(*(Fraction(c) for c in BARRIER["cone"]["D"]))
N = combine((1, times([Root3(1), Root3(0, Fraction(2, 3))], D)), (1, polynomial(0, 0, 1)))        # Gam = N/D
N1 = combine((1, times(derivative(N), D)), (-1, times(N, derivative(D))))                         # Gam' = N1/D^2
VALUE1, SLOPE1 = at(N, W1) / at(D, W1), at(N1, W1) / at(times(D, D), W1)
OUTER = [VALUE1, SLOPE1, Root3(H)]                                                                 # Gam in powers of w - w1


def cone_condition(n, d, n1, w):
    """F d^4 for Gam = n/d, Gam' = n1/d^2, where w is the polynomial that stands for w"""
    ww = times(w, w)
    first = times(times(n, n1), combine((2, n), (-2, d), (1, times(d, ww))))
    second = times(times(combine((1, polynomial(1)), (-1, ww)), w), times(n1, n1))
    third = times(w, times(times(n, d), times(n, d)))
    # F d^4 = 2 (n/d)(n1/d^2)(2n/d - 2 + w^2) d^4 - (1-w^2) w (n1/d^2)^2 d^4 - 4 w (n/d)^2 d^4
    return combine((2, first), (-1, second), (-4, third))


def check_cone():
    pieces = grid(np.linspace(0, up_to(float(W1)), 401), [0, 1])
    increasing = cover(pieces, lambda b: (enclose(D, sides(b)[0]).lo > 0) & (enclose(N1, sides(b)[0]).lo > 0))
    require(increasing > 0 and SLOPE1.enclosure().lo > 0 and H > 0, f"cone: D > 0 on [0, w1] and Gam' > 0 for w >= 0, {increasing} intervals")
    F = cone_condition(N, D, N1, polynomial(0, 1))
    require(all(c.a == c.b == 0 for c in F[:3]), "cone: the coefficients of 1, w, w^2 in F D^4 vanish (exact)")
    boxes = cover(pieces, lambda b: enclose(F[3:], sides(b)[0]).lo > 0)
    require(boxes > 0, f"cone: F D^4 / w^3 > 0 on [0, w1], {boxes} intervals")
    lows = [float(c.enclosure().lo) for c in cone_condition(OUTER, polynomial(1), derivative(OUTER), polynomial(W1, 1))]
    require(min(lows) > 0, f"cone: for w >= w1 the {len(lows)} coefficients of F in powers of w - w1 are positive, least {min(lows):.3g}")


def Gam(w):
    """Gam of a Jet w >= 0.  Every box must lie on one side of w1."""
    x = w.value
    inner = x.hi <= float(W1)
    if np.any(~inner & (x.lo < float(W1))):
        raise ValueError("a box crosses w1")
    y = Interval(np.minimum(x.lo, float(W1)), np.minimum(x.hi, float(W1)))
    d, d1 = enclose(D, y), enclose(derivative(D), y)
    z = x - Root3(W1).enclosure()
    value = [1 + 2 * y / SQRT3 + y.square() / d, enclose(OUTER, z)]
    slope = [2 / SQRT3 + y * (2 * d - y * d1) / d.square(), enclose(derivative(OUTER), z)]
    choose = [Interval(np.where(inner, a.lo, b.lo), np.where(inner, a.hi, b.hi)) for a, b in (value, slope)]
    return w.chain(*choose)


# ---------------------------------------------------------------------------------------------------------------
# The body barrier.  p = 1 - P, q = 1 - Q, e = y - 1, kappa = e^2/p, u = kappa/k0(e).
#     L is a polynomial in (u, e) for 1 <= u <= u1, and L = L(u1, e) + c (kappa - u1 k0(e)) for u >= u1.
# Claim of the lemma: 0 < e < 2 and kappa >= k0(e) imply q >= min(e^2 exp L, 4).
# ---------------------------------------------------------------------------------------------------------------
body = BARRIER["body"]
K0, U1, C_TAIL = [float(c) for c in body["k0"]], float(body["u1"]), float(body["tail_slope"])
L_COEFFICIENTS = np.array(body["L"]) + 0.0
if "--control" in sys.argv:
    L_COEFFICIENTS[0, 0] += 0.02
SCALE_U, SCALE_E = 2 / (interval(U1) - 1), 2 / interval(float(body["e_max"]))    # L is stored in the variables 2(u-1)/(u1-1) - 1, 2e/e_max - 1


def two_variable_polynomial(c, x, y):
    s = interval(0.0)
    for row in reversed(range(c.lo.shape[0])):
        r = interval(0.0)
        for k in reversed(range(c.lo.shape[1])):
            r = r * y + c[row, k]
        s = s * x + r
    return s


def coefficient_derivative(c, axis):
    n = np.arange(1, c.lo.shape[axis]).astype(float)
    return c[1:, :] * n[:, None] if axis == 0 else c[:, 1:] * n[None, :]


_L = interval(L_COEFFICIENTS)
_Lu, _Le = coefficient_derivative(_L, 0), coefficient_derivative(_L, 1)
_Luu, _Lue, _Lee = coefficient_derivative(_Lu, 0), coefficient_derivative(_Lu, 1), coefficient_derivative(_Le, 1)


def L_jets(u, e):
    """L, L_u and L_e of the polynomial part, as Jets in (u, e)"""
    x, y = (u - 1) * SCALE_U - 1, e * SCALE_E - 1
    lu, le = two_variable_polynomial(_Lu, x, y) * SCALE_U, two_variable_polynomial(_Le, x, y) * SCALE_E
    luu = two_variable_polynomial(_Luu, x, y) * SCALE_U * SCALE_U
    lue = two_variable_polynomial(_Lue, x, y) * SCALE_U * SCALE_E
    lee = two_variable_polynomial(_Lee, x, y) * SCALE_E * SCALE_E
    return Jet(two_variable_polynomial(_L, x, y), lu, le), Jet(lu, luu, lue), Jet(le, lue, lee)


def horner(coefficients, x):
    s = 0.0
    for c in reversed(coefficients):
        s = s * x + c
    return s


K0_1 = [interval(c) * i for i, c in enumerate(K0)][1:]                          # k0'
K0_2 = [c * i for i, c in enumerate(K0_1)][1:]                                  # k0''


def residual(u, e):
    """R = (1-p) A (kappa - 1/E) + 2 (1+e) G (e + 1/E) - (1+e)^2 G^2, E = exp L, A = kappa L_kappa, G = 2 + 2A + e L_e (L_e at fixed kappa)"""
    L, Lu, Le = L_jets(u.value, e.value)
    k = horner(K0, e)
    k1 = Jet(horner(K0_1, e.value), 0.0, horner(K0_2, e.value))
    kappa, A, inverse_E = u * k, u * Lu, (-L).exp()
    G = 2 + 2 * A + e * Le - e * A * k1 / k                                     # L_e at fixed kappa is Le - u L_u k0'/k0
    p = e.square() / kappa
    return (1 - p) * A * (kappa - inverse_E) + 2 * (1 + e) * G * (e + inverse_E) - ((1 + e) * G).square()


def condition_i_body(boxes):
    """(i) for 1 <= u <= u1: R > 0, or L < 0, or e^2 exp L > 4 on the whole box (u, e)"""
    u, e = sides(boxes)
    L = L_jets(u, e)[0].value
    return (L.hi < 0) | ((e.square() * L.exp()).lo > 4) | (lower_bound(residual, u, e) > 0)


def condition_i_tail(boxes):
    """(i) for u >= u1, in the variables e and s = u1 k0(e)/kappa in [0, 1].  R is divided by kappa^2."""
    e, s = sides(boxes)
    L, _, Le = (j.value for j in L_jets(interval(np.full(len(boxes), U1)), e))  # at u = u1
    k1 = U1 * horner(K0, e)
    z = s / k1                                                                  # 1/kappa
    c = interval(C_TAIL)
    positive_s = Interval(np.maximum(s.hi, 1e-300))
    largest = ((-L).exp() * (c * k1 * (1 - 1 / positive_s)).exp()).hi           # 1/E = exp(-L(u1,e) - c (kappa - k1)) grows with s
    inverse_E = Interval(np.zeros(len(boxes)), np.where(s.hi > 0, largest, 0.0))
    G = (2 + e * Le - e * c * U1 * horner(K0_1, e)) * z + 2 * c                 # G/kappa
    R = (1 - e.square() * z) * c * (1 - inverse_E * z) + 2 * (1 + e) * G * (e + inverse_E) * z - ((1 + e) * G).square()
    return ((e.square() * L.exp()).lo > 4) | (R.lo > 0)


def condition_ii(boxes):
    """(ii) for kappa = k0(e).  If q <= min(e^2 exp L, 4), then w^2 = (q - p)/P <= e^2 om^2 with om below, and the cone barrier
    gives (1+e)/P = Y <= Gam(e om).  The box is accepted if (1+e)/P > Gam(e om); both sides are divided by e after subtracting 1."""
    e = sides(boxes)[0]
    L = L_jets(interval(np.ones(len(boxes))), e)[0].value
    k = horner(K0, e)
    P = 1 - e.square() / k
    four_over_ee = Interval(down_to(4 / e.square().hi), np.where(e.lo > 0, up_to(4 / np.maximum(e.square().lo, 1e-300)), np.inf))
    largest = Interval(np.minimum(L.exp().lo, down_to(four_over_ee.lo)), np.minimum(L.exp().hi, four_over_ee.hi))
    om = ((largest - 1 / k) / P).sqrt()
    w = e * om
    gam_part = 2 * om / SQRT3 + e * om.square() / enclose(D, w)                 # (Gam(w) - 1)/e, for w <= w1
    return (w.hi < float(W1)) & ((gam_part - (1 + e / k) / P).hi < 0)


def down_to(x):
    return np.nextafter(x, 0)


def check_body():
    unit = np.linspace(0, 1, 31)
    n = cover(grid(np.linspace(1, U1, 66), np.linspace(0, 2, 41)), condition_i_body)
    require(n > 0, f"body: condition (i) for 1 <= u <= u1, {n} boxes")
    n = cover(grid(np.linspace(0, 2, 61), unit), condition_i_tail)
    require(n > 0, f"body: condition (i) for u >= u1, {n} boxes")
    n = cover(grid(np.linspace(0, 2, 201), [0, 1]), condition_ii)
    require(n > 0, f"body: condition (ii), {n} boxes")
    require((interval(K0[0]) - interval(8.0) / 3).lo > 0, "body: k0(0) > 8/3")


# ---------------------------------------------------------------------------------------------------------------
# The finite list.  A ray with Y >= 1 has Y = Gam(w) for one w >= 0.  On a box in (w, Z) we use linear upper bounds
# for Y and for X.  The expression Y/2 + nu X - k Z is then at most its maximum over the four corners.  A corner is
# harmless if a convex combination of points of V (moved to larger Z where needed) is at least as good for all
# nu >= 0 and k >= 0.  Boxes are split until all corners are harmless.
# ---------------------------------------------------------------------------------------------------------------
W_END = 8.0
SHIFT = 5e-8                                                                    # V was moved by 1e-7; half of it absorbs the rounding errors


class Domination:
    """Finds, for points (Z, X, Y), three points v_i of the list and weights t_i >= 0 with sum 1 such that
    sum t_i Z_i <= Z, sum t_i X_i >= X, sum t_i Y_i >= Y."""

    def __init__(self, V):
        # A larger Z, a smaller X and a smaller Y only lower the expression, because k, nu >= 0.  So shifted copies may be
        # added.  The small random change of X keeps them from being coplanar with the old points, so that each point
        # lies under one triangle only.
        V = np.concatenate([V, V[[V[:, 2].argmin()]] - [0, 1e-6, 0.1]])
        lower = 1e-6 * np.random.default_rng(0).random(len(V))
        self.V = np.concatenate([V, np.c_[V[:, 0] + 5, V[:, 1] - lower, V[:, 2]]])
        hull = ConvexHull(self.V)
        top = hull.equations[:, 1] > 1e-12
        self.triangles, planes = self.V[hull.simplices[top]], hull.equations[top]
        self.coefficients = -planes[:, [0, 2, 3]] / planes[:, [1]]              # X = c0 Z + c1 Y + c2 on the plane

    def __call__(self, points):
        return np.concatenate([self.check(part) for part in np.array_split(points, len(points) // 4000 + 1)])

    def check(self, points):
        Z, X, Y = points.T
        target = np.c_[Z - SHIFT, Y + SHIFT, np.ones(len(Z))]
        facet = (target @ self.coefficients.T).argmin(1)                        # the lowest plane is the upper side of the hull
        T = self.triangles[facet]                                               # rows (Z_i, X_i, Y_i)
        system = np.stack([T[:, :, 0], T[:, :, 2], np.ones(T.shape[:2])], 1)
        t = np.maximum(np.linalg.solve(system, target[:, :, None])[:, :, 0], 0)
        # The search above need not be exact.  The proof is the next step, in interval arithmetic, with the weights t_i / sum t.
        t = [interval(t[:, i]) for i in range(3)]
        z, x, y = ((t[0] * T[:, 0, j] + t[1] * T[:, 1, j] + t[2] * T[:, 2, j]) / (t[0] + t[1] + t[2]) for j in range(3))
        return (z.hi <= Z) & (x.lo >= X) & (y.lo >= Y)


dominated = Domination(V)


def barrier_bound(boxes_w, Z):
    """On boxes in (w, Z): a number q0 such that q >= q0 for every ray in the box, or 0.  From the body barrier, and q >= e^2 for e >= 2."""
    e = Gam(jet(boxes_w)).value / Z - 1
    p = (1 - 1 / Z).maximum(0.0)
    f = Interval(np.clip(e.lo, 1e-9, 2.0), np.clip(e.hi, 1e-9, 2.0))            # the part e <= 2
    k = horner(K0, f)
    inverse_u = p / f.square() * k                                              # k0(e)/kappa
    valid = (e.lo > 1e-6) & ((e.lo >= 2) | (inverse_u.hi <= 1))
    u_low = np.maximum(down_to(1 / np.maximum(inverse_u.hi, 1e-12)), 1)         # u >= u_low on the box
    u_high = np.nextafter(1 / np.maximum(inverse_u.lo, 1e-12), np.inf)
    at_u1 = L_jets(interval(np.full(len(e.lo), U1)), f)[0].value
    L_inner = L_jets(Interval(np.minimum(u_low, U1), np.clip(u_high, 1, U1)), f)[0].value.lo
    L_tail = (at_u1 + interval(C_TAIL) * (interval(u_low) - U1) * k).lo         # L grows with u in the tail
    L_low = np.where(u_low >= U1, L_tail, np.where(u_high >= U1, np.minimum(L_inner, at_u1.lo), L_inner))
    q0 = np.minimum((f.square() * interval(np.minimum(L_low, 9.0)).exp()).lo, 4.0)
    return np.where(valid, np.where(e.lo >= 2, 4.0, q0), 0.0), valid, inverse_u


def at_corner(constant, slope_w, slope_Z, w, Z, a, b, more=0.0):
    """Enclosure of constant + slope_w (w - centre) + slope_Z (Z - centre) + more at the corner (a, b) of the box, a, b = -1 or 1"""
    return interval(constant) + interval(slope_w) * (a * w.radius) + interval(slope_Z) * (b * Z.radius) + more


def corners(boxes):
    """The corners (Z, X, Y) of linear upper bounds for X and Y on boxes (w, Z): array boxes x 4 x 3"""
    w, Z = sides(boxes)
    n, zero = len(boxes), np.zeros(len(boxes))
    Y = linear_upper_bound(lambda a, z: Gam(a), w, Z)
    bounds = [linear_upper_bound(lambda a, z: 2 * Gam(a) - Gam(a).square() / z, w, Z),       # (y-1)^2 <= q
              linear_upper_bound(lambda a, z: 1 - a.square(), w, Z)]                          # cone barrier
    q0, valid, inverse_u = barrier_bound(w, Z)
    flat = up_to(1 - q0)                                                                      # X = Z (1-q) <= Z flat
    bounds.append((np.where(valid, up_to((interval(Z.centre) * interval(flat)).hi), 1e9), zero, flat, zero))
    for tail in (False, True):                                                                # body barrier with its derivatives
        with np.errstate(divide="ignore"):
            u = Interval(down_to(1 / np.maximum(inverse_u.hi, 1e-300)), np.nextafter(1 / np.maximum(inverse_u.lo, 1e-300), np.inf))
        inside = valid & (Gam(jet(w)).value / Z).hi.__lt__(3) & ((u.lo >= U1) & (u.hi < 60) if tail else (u.lo >= 1) & (u.hi <= U1))
        i = np.where(inside)[0]
        if not len(i):
            continue

        def X_bound(a, z):
            """Z (1 - e^2 exp L)"""
            e = Gam(a) / z - 1
            kappa = e.square() / (1 - 1 / z)
            k = horner(K0, e)
            u = jet(np.full(len(i), U1)) if tail else kappa / k
            L, Lu, Le = L_jets(u.value, e.value)
            L = Jet(L.value, Lu.value * u.d1 + Le.value * e.d1, Lu.value * u.d2 + Le.value * e.d2)
            if tail:
                L = L + C_TAIL * (kappa - U1 * k)
            return z * (1 - e.square() * L.exp())

        k, s1, s2, r = linear_upper_bound(X_bound, w[i], Z[i])
        # q >= min(e^2 exp L, 4) gives X <= max(Z (1 - e^2 exp L), -3 Z).  Use the linear bound only if it is >= -3 Z on the box.
        excess = np.min([at_corner(k, s1, s2, w[i], Z[i], a, b, 3 * at_corner(Z[i].centre, 0.0, 1.0, w[i], Z[i], a, b)).lo
                         for a in (-1, 1) for b in (-1, 1)], 0)
        part = [np.full(n, 1e9), zero.copy(), zero.copy(), zero.copy()]
        for whole, values in zip(part, (np.where(excess > 0, k, 1e9), s1, s2, r)):
            whole[i] = values
        bounds.append(tuple(part))
    bounds = np.array(bounds)                                                                 # bound x (constant, slope w, slope Z, error) x box
    best = (bounds[:, 0] + bounds[:, 3]).argmin(0)
    X = bounds[best, :, np.arange(n)].T
    out = []
    for a in (-1, 1):
        for b in (-1, 1):
            z = at_corner(Z.centre, 0.0, 1.0, w, Z, a, b)
            out.append(np.c_[z.lo, at_corner(X[0], X[1], X[2], w, Z, a, b).hi, at_corner(Y[0], Y[1], Y[2], w, Z, a, b).hi])
    return np.stack(out, 1)


def up_to(x):
    return np.nextafter(x, np.inf)


def Z_top(w):
    """Our choice, any number >= 1 is allowed: for Z >= Z_top only the cone barrier is used.  About where u = 1."""
    Y = float(Gam(jet(np.array([w]))).value.hi[0])
    lo, hi = 1.0, Y
    for _ in range(60):
        z = (lo + hi) / 2
        e = Y / z - 1
        lo, hi = (z, hi) if e * e > horner(K0, min(e, 3)) * (1 - 1 / z) else (lo, z)
    return max(hi, Y * Y / (2 * Y - 1 + w * w))


def check_list():
    end = Gam(Jet(Interval(np.array([W_END])), 1.0))
    require(end.d1.hi[0] < 4 * NU0 * W_END and SLOPE1.enclosure().lo > (2 * Root3(H * W1).enclosure()).hi,
            f"list: Gam(w)/2 + nu (1 - w^2) decreases for w >= {W_END:g} and nu >= {NU0}")   # Gam'/(4w) decreases and is below nu0 at W_END
    ends = np.array([[1, 1, 1], [1, 1 - W_END**2, end.value.hi[0]]])                          # the cases Y <= 1 and w >= W_END
    require(dominated(ends).all(), "list: the cases Y <= 1 and w >= 8 are dominated")
    knots = np.r_[np.linspace(0, float(W1), 49), np.linspace(float(W1), W_END, 57)[1:]]
    top, start = [], []
    for a, b in zip(knots, knots[1:]):
        z = max(Z_top(a), Z_top(b))
        x = np.linspace(a, b, 21)
        top.append(np.c_[np.full(20, z), (1 - interval(x[:-1]).square()).hi, Gam(jet(x[1:])).value.hi])
        edges = 1 + (z - 1) * np.linspace(0, 1, 25) ** 2
        edges[-1] = z
        start.append(grid([a, b], edges))
    require(dominated(np.concatenate(top)).all(), "list: rays with Z >= Z_top(w), w <= 8, are dominated")
    n = cover(np.concatenate(start), lambda b: dominated(corners(b).reshape(-1, 3)).reshape(-1, 4).all(1))
    require(n > 0, f"list: rays with Z <= Z_top(w), w <= 8, are dominated by the {len(V)} points, {n} boxes")


if __name__ == "__main__":
    if set(sys.argv[1:]) - {"--control"}:
        raise SystemExit(__doc__)
    check_cone()
    check_body()
    check_list()
