"""Is L_g(c_t)^2 < 12.433 Area(g) for the level curves c_t used in the sweepouts?  (statement (C4) of the paper)

The paper reduces this to statements about numbers.  Setting: two points at distance 1 on a surface of diameter <= D,
a level 0 <= t < 1, b the distance to the nearer point, a = b + t, and on the level curve (M is Lambda in the paper)
    M = log(4ab/(1-t^2))/2 >= 0,   |I| <= arccos e^{-M},   c = 1/cos^2 I,   T = int dnu/b,   T + T' = int (1/a + 1/b) dnu.
For a cell [t0,t1] x [T0,T1] the certificate gives a potential U(M,I) = sum c_jk M^j f_k(I), f = (tan I, I, I^3, I^5),
and prices q1, q2, q4 >= 0 and q3.  With  h(q) = max over the points (Z,X,Y) of ray_points.json of (c Y + U_I X)/2 - q Z,
the program proves on the whole range of (M, I) that
    (1)  U_I >= 2 nu0 c,
    (2)  U_M tan(I)/2 + ( b (h(q1) - q4) + a (h(q2) - q3 - q4) )/(a+b) < 0,
and that the resulting bound for L_g(c_t)^2/Area(g) satisfies
    (3)  2 pi (q1 + q2) + q3 T + q4 S < 12.433,   S a bound for T + T'.
It also proves that the cells cover the region of (t,T) that the paper needs:
    first    D = 1, farthest pair:             0 <= t < 1, without the steps  t in [tau_i, tau_{i+1}], T > T_i
    second   D and S from these steps:         0 <= t <= 0.6
    ends     D = 1.1 and also b <= 2(1-t):     0.6 <= t < 1

Run:      python level_bound.py first | second | ends  [workers]      (the parts are independent and can run at the same time)
Control:  python level_bound.py first | second  --control             multiplies the prices q1, q2 by 0.98; (2) must then fail.

Not covered here: the reduction itself, and the list of points (ray_bound.py).
"""
import json
import os
import sys
from multiprocessing import Pool

import numpy as np

from intervals import PI, Interval, Jet, interval, jet, quarters, sides, variables

HERE = os.path.dirname(os.path.abspath(__file__))
_points = json.load(open(os.path.join(HERE, "ray_points.json")))
NU0, (VZ, VX, VY) = _points["nu0"], np.array(_points["points"]).T
TARGET = 12.433
DELTA = 0.115                                                       # R = (1 - DELTA)/(2D), see second_pair
D_STAR, S_STAR = 1.0590, 10.8281                                    # the numbers in the paper; the program uses its own sharper bounds
# (tau_i, tau_{i+1}, T_i): the levels on which the first pair may fail
STEPS = [(0.0, 0.01, 5.58), (0.01, 0.02, 5.63), (0.02, 0.03, 5.685), (0.03, 0.035, 5.745), (0.035, 0.04, 5.775), (0.04, 0.044, 5.82),
         (0.044, 0.047, 5.855), (0.047, 0.049, 5.885), (0.049, 0.05, 5.902), (0.05, 0.051, 5.918), (0.051, 0.052, 5.932)]
T_MAX = 6.2832                                                      # > 2 pi
BATCH = 256                                                         # boxes that are treated together


def sin(x):
    return (PI / 2 - x).cos()


def cap(t, T, D):
    """Upper bound s for b when T >= pi:  s^2 + m^2 - 2 m s cos(T/2) = D^2,  m = (1-t)/2"""
    m = (1 - t) / 2
    k = m * (T / 2).cos()
    return k + (k.square() + interval(D).square() - m.square()).sqrt()


# ---------------------------------------------------------------------------------------------------------------
# The second pair: two opposite points of a bad level of the first pair (Section "Curvature near two opposite points" of the paper)
# ---------------------------------------------------------------------------------------------------------------
def second_pair(tau0, tau1, T_low):
    """(D, S0): the distance of opposite points is >= 1/D, and S0 = 4 pi - 2 ub(R) bounds T + T' at the levels |t| <= DELTA"""
    distance = (1 - interval(tau1)) * sin(interval(T_low) / 4)
    D = float((1 / distance).hi)
    R = interval(float(distance.lo)) * (1 - interval(DELTA)) / 2
    x, y = np.linspace(tau0, tau1, 9), np.linspace(T_low, 6.2831854, 801)
    i, j = (v.ravel() for v in np.meshgrid(range(8), range(800)))
    tau, T = Interval(x[i], x[i + 1]), Interval(y[j], y[j + 1])
    s = cap(tau, T, 1.0)
    cos_Im = ((1 - tau.square()) / (4 * s * (s + tau))).sqrt()
    Im = cos_Im.arccos()

    def digons(length, Om):
        """length (Om + xi(Om) (Om + 4 Im)), xi = 2x/(1-x), x = tan(Om/4) tan(Im)"""
        Om = Om.maximum(0.0)
        x = (Om / 4).tan() * Im.tan()
        if np.any(x.hi >= 1):
            raise SystemExit("NOT PROVED: tan(Om/4) tan(Im) < 1 fails")
        return length * (Om + 2 * x / (1 - x) * (Om + 4 * Im))

    Delta = digons(s, 2 * PI - T) + digons(s + tau, 2 * PI - T * (1 - tau) / (1 + tau))
    ub = cos_Im * R / (s * T) * 4 * PI * (1 - Delta / (4 * PI * R)).maximum(0.0).square()
    return D, float((4 * PI - 2 * interval(ub.lo.min())).hi)


def S_at(S0, t):
    """Bound for T + T' at the level t, from S0"""
    return S0 if t <= DELTA else float((interval(S0) * (1 - interval(DELTA)) / (1 - interval(t))).hi)


# ---------------------------------------------------------------------------------------------------------------
# One cell
# ---------------------------------------------------------------------------------------------------------------
def largest_M(t0, t1, T0, D, part):
    """Upper bound for M on the cell, from the bounds for b"""
    knots = np.linspace(t0, t1, 65)
    t = Interval(knots[:-1], knots[1:])
    b = D - t
    if T0 >= 3.15:
        b = b.minimum(cap(t, interval(T0), D))                       # cap decreases in T
    e2M = (4 * b * (b + t) / (1 - t.square())).hi if t1 < 1 else np.full(64, np.inf)
    if part == "first":
        e2M = np.minimum(e2M, (4 / (1 + t)).hi)                      # b <= 1 - t and a <= 1
    if part == "ends":
        e2M = np.minimum(e2M, (8 * (2 - t) / (1 + t)).hi)            # b <= 2 (1 - t) and a <= 2 - t
    return float((interval(e2M.max()).log() / 2).hi)


def h(c, A, prices):
    """For each price q the function h(q) = max over V of (c Y + A X)/2 - q Z, as a Jet, on a batch of neighbouring boxes.
    This is the only place where plain double precision with an error term is used instead of intervals."""
    c0, c1 = c.value.lo.min(), c.value.hi.max()
    a0, a1 = A.value.lo.min(), A.value.hi.max()

    def ends(c_lo, c_hi, A_lo, A_hi, z, x, y, q):
        """bounds of the expression; the last term is more than its five rounding errors"""
        lo = c_lo * y / 2 + np.minimum(A_lo * x, A_hi * x) / 2 - q * z
        hi = c_hi * y / 2 + np.maximum(A_lo * x, A_hi * x) / 2 - q * z
        error = 1e-15 * (c_hi * y + np.maximum(abs(A_lo), abs(A_hi)) * abs(x) + q * z)
        return lo - error, hi + error

    out = []
    for q in prices:
        lo, hi = ends(c0, c1, a0, a1, VZ, VX, VY, q)
        keep = hi >= lo.max()                                        # only these points can give the maximum on the batch
        z, x, y = VZ[keep], VX[keep], VY[keep]
        lo, hi = ends(*(v[:, None] for v in (c.value.lo, c.value.hi, A.value.lo, A.value.hi)), z, x, y, q)
        best = lo.max(1)
        active = hi >= best[:, None]
        Y = Interval(np.where(active, y, np.inf).min(1), np.where(active, y, -np.inf).max(1)) / 2
        X = Interval(np.where(active, x, np.inf).min(1), np.where(active, x, -np.inf).max(1)) / 2
        out.append(Jet(Interval(best, hi.max(1)), Y * c.d1 + X * A.d1, Y * c.d2 + X * A.d2))
    return out


def margins(M, I, t0, t1, coefficients, prices):
    """The three functions of (M, I) that must be positive: (1), and minus the left side of (2) at t = t0 and t = t1.
    For fixed (M, I) the left side of (2) is monotone in t, because a/(a+b) = (1 + r)/2 with r = t/sqrt(t^2 + e^{2M}(1-t^2))."""
    q1, q2, q3, q4 = prices
    tan = I.tan()
    c, I2 = tan.square() + 1, I.square()
    f = (tan, I, I2 * I, I2 * I2 * I)
    f1 = (c, jet(1.0), 3 * I2, 5 * I2 * I2)
    U_I, U_M = jet(0.0), jet(0.0)
    for j in reversed(range(4)):
        U_I = U_I * M + sum((f1[k] * coefficients[j][k] for k in range(4)), jet(0.0))
        if j:
            U_M = U_M * M + sum((f[k] * (interval(coefficients[j][k]) * j) for k in range(4)), jet(0.0))
    at_x1, at_x2 = h(c, U_I, (q1, q2))
    at_x1, at_x2 = at_x1 - q4, at_x2 - q3 - q4
    mean, half_difference = U_M * tan / 2 + (at_x1 + at_x2) / 2, (at_x2 - at_x1) / 2
    e2M = (2 * M).exp()
    out = [U_I - 2 * NU0 * c]
    for t in (jet(t0), jet(t1)):
        r = t / (e2M * (1 - t.square()) + t.square()).sqrt()
        out.append(-(mean + half_difference * r))
    return out


def positive(boxes, *cell):
    """For each box: are the three margins positive on it?  (value at the centre minus gradient times half widths)"""
    M, I = sides(boxes)
    ok = np.ones(len(boxes), bool)
    at_centre = margins(*variables(Interval(M.centre), Interval(I.centre)), *cell)
    on_box = margins(*variables(M, I), *cell)
    for value, slope in zip(at_centre, on_box):
        low = value.value - interval(slope.d1.magnitude) * M.radius - interval(slope.d2.magnitude) * I.radius
        ok &= low.lo > 0
    return ok


def check_cell(cell, coefficients, prices, part, D, S, limit=400_000):
    """Proves (1), (2), (3) on one cell.  Returns the number of boxes, or 0 if this fails."""
    t0, t1, T0, T1 = cell
    q1, q2, q3, q4 = prices
    bound = 2 * PI * (interval(q1) + q2) + (interval(q3) * T0).maximum(interval(q3) * T1) + (interval(q4) * S if S else 0.0)
    if min(q1, q2, q4) < 0 or (q4 > 0 and not S) or not bound.hi < TARGET:
        return 0
    M1 = largest_M(t0, t1, T0, D, part)
    I1 = float((-interval(M1)).exp().arccos().hi)                    # both sides are even in I, so I >= 0 is enough
    x, y = np.linspace(0, M1, 9), np.linspace(0, I1, 9)
    x[-1], y[-1] = M1, I1
    boxes = np.array([(a, b, c, d) for a, b in zip(x, x[1:]) for c, d in zip(y, y[1:])])
    done = 0
    while True:
        M, I = sides(boxes)
        boxes = boxes[(I.cos() * M.exp()).hi >= 1]                # the other boxes have cos I < e^{-M}
        if not len(boxes):
            return max(done, 1)
        ok = np.concatenate([positive(boxes[k:k + BATCH], t0, t1, coefficients, prices) for k in range(0, len(boxes), BATCH)])
        done, boxes = done + int(ok.sum()), boxes[~ok]
        if not len(boxes):
            return max(done, 1)
        if done + 4 * len(boxes) > limit or (boxes[:, 1] - boxes[:, 0]).min() < 1e-6:
            return 0
        boxes = quarters(boxes)


# ---------------------------------------------------------------------------------------------------------------
# The three parts
# ---------------------------------------------------------------------------------------------------------------
def setting(part, t1):
    """(D, S) for a cell that ends at t1.  A larger D or S only allows more, so the largest values cover all steps."""
    if part == "first":
        return 1.0, None
    pairs = [second_pair(*step) for step in STEPS]
    D, S0 = max(p[0] for p in pairs), max(p[1] for p in pairs)
    if not (D < D_STAR and S0 < S_STAR):
        raise SystemExit("NOT PROVED: D_* < %g and S_* < %g" % (D_STAR, S_STAR))
    if part == "second":
        return D, (S_at(S0, t1) if t1 <= 0.15 else None)
    if not (1 / (interval(1) / D - (1 - interval(1) / D) / 2)).hi < 1.1:       # the pairs with a sliding end point
        raise SystemExit("NOT PROVED: D < 1.1 for the ends")
    return 1.1, None


def needed_T(part, t0, t1):
    """The cells over [t0, t1] must reach from T = 0 to this number"""
    if part == "first":
        for tau0, tau1, T_low in STEPS:
            if tau0 <= t0 and t1 <= tau1:
                return T_low
    if part == "second" and t1 <= 0.15:                             # T <= (T + T')(1 + t)/2, because a <= b (1+t)/(1-t)
        S = setting(part, t1)[1]
        return min(T_MAX, float((interval(S) * (1 + interval(t1)) / 2).hi))
    return T_MAX


def check_cover(part, cells):
    """Over each interval between neighbouring ends t0, t1 the T-intervals of the cells must join up from 0 to needed_T."""
    first, last = {"first": (0.0, 1.0), "second": (0.0, 0.6), "ends": (0.6, 1.0)}[part]
    ends = sorted({x for cell in cells for x in cell[:2]} | {first, last})
    for a, b in zip(ends, ends[1:]):
        if first <= a and b <= last:
            reach = 0.0
            for T0, T1 in sorted(cell[2:] for cell in cells if cell[0] <= a and b <= cell[1]):
                if T0 <= reach:
                    reach = max(reach, T1)
            if reach < needed_T(part, a, b):
                raise SystemExit(f"NOT PROVED: over t in [{a}, {b}] the cells reach only T = {reach}")


def job(arguments):
    part, D, S, (cell, coefficients, prices) = arguments
    return cell, check_cell(cell, coefficients, prices, part, D, S)


def main():
    arguments = [a for a in sys.argv[1:] if a != "--control"]
    if not arguments or arguments[0] not in ("first", "second", "ends"):
        raise SystemExit(__doc__)
    part, workers = arguments[0], int(arguments[1]) if len(arguments) > 1 else 2
    certificate = json.load(open(os.path.join(HERE, "level_certificate.json")))[part]
    if "--control" in sys.argv:
        certificate = [(cell, u, (0.98 * q1, 0.98 * q2, q3, q4)) for cell, u, (q1, q2, q3, q4) in certificate]
    settings = {t1: setting(part, t1) for t1 in {cell[1] for cell, _, _ in certificate}}
    check_cover(part, [tuple(cell) for cell, _, _ in certificate])
    boxes = 0
    with Pool(workers) as pool:
        for cell, n in pool.imap_unordered(job, [(part, *settings[entry[0][1]], entry) for entry in certificate], chunksize=4):
            if not n:
                pool.terminate()
                raise SystemExit("NOT PROVED: part %s on t in [%g, %g], T in [%g, %g]" % (part, *cell))
            boxes += n
    D = max(d for d, _ in settings.values())
    if part == "second":
        print(f"proved: D_* < {D_STAR} and S_* < {S_STAR}")
    print(f"proved: part {part}, {len(certificate)} cells, {boxes} boxes, D = {D:.5f}: "
          f"L^2/Area < {TARGET}, so 4 sqrt(pi {TARGET}) = {4 * (np.pi * TARGET) ** 0.5:.5f}")


if __name__ == "__main__":
    main()
