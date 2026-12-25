"""Certified lower bound for beta^2/Area on spheres with first eigenvalue of -Laplacian + K positive.  (Section "The lower bound")

Input: certificate.json, a list of integers.  On the triangle F = (A, E, O), with t = log(2x) and s = sqrt3 y/x, they define two bicubic
Hermite functions Z, v and three continuous piecewise polynomials d_1, d_2, d_3.  The metric is
    g = r^4 e^{2(Z - v)} (dx^2 + dy^2)  on F,  with Z constant and v = 0 for t < t_0,  continued by the symmetries of the doubled triangle.

What is checked, with the names of the paper:
  (S)  exact:  in each cell the Bernstein coefficients satisfy L_k >= q1_k^2 + 3 q2_k^2, where L = -x^2 Lap Z, q1 = v_t - s v_s, q2 = v_s.
               In at least one cell all 16 inequalities are strict.
  (M)  exact:  the outward normal derivative of 2 log r + Z is >= 0 on the three edges of F.
  (T)  exact:  t_0 <= -1, and on the line t = t_0: Z is constant, Z_t <= 0, v = 0.
  (G)  exact:  d_1 = 0 on t = t_0, d is continuous across the edges EO and BO, and d >= tau on the side BC and at the tip B.
  (D)  ball arithmetic:  |grad d|_g <= kappa in each cell.
  Area ball arithmetic:  an upper bound for Area(g).
Then dist_g(A, BC) >= tau/kappa and the paper gives sup beta^2/Area >= 4 tau^2/(kappa^2 Area).  Printed bounds are rounded to the safe side.

Run:      python check_metric.py [workers]            (python-flint)
Controls: --corrupt-z lowers one value of Z by 1/100 and --corrupt-v raises one slope of v by 1/2: (S) must fail.
          --corrupt-glue raises d_2 by 1/10 at one point of the edge EO: (G) must fail.
          --corrupt-d raises one coefficient of d_1 by 1/10: the certified number must drop, because kappa grows.
Not covered here: the proof that these conditions imply the bound.  It is in the paper.
"""
import json
import os
import sys
from functools import lru_cache
from math import comb
from multiprocessing import Pool

from flint import arb, ctx
from flint import fmpq as Q

ctx.prec = 100
E_RANGE = Q(1, 8)                       # a cell is cut until E = 6t + 2(Z - v) varies by at most this much
GAP, DEPTH = Q(1, 50000), 5                 # a piece is cut again while its bound for kappa^2 is this far above a value that is attained
FLAGS = ("--corrupt-z", "--corrupt-v", "--corrupt-glue", "--corrupt-d")


def require(condition, message):
    if not condition:
        raise ValueError("NOT PROVED: " + message)


# ---------------------------------------------------------------------------------------------------------------
# Polynomials on a rectangle: A[k][l] are the Bernstein coefficients, k for t and l for s.  The polynomial lies
# between the least and the largest coefficient, and the coefficients on an edge belong to the restriction to it.
# ---------------------------------------------------------------------------------------------------------------
def swap(A):
    return [list(row) for row in zip(*A)]


def combine(*terms):
    """sum of number * polynomial, all of the same degree"""
    first = terms[0][1]
    return [[sum(c * A[k][l] for c, A in terms) for l in range(len(first[0]))] for k in range(len(first))]


def flat(A):
    return [x for row in A for x in row]


def raise_t(A):
    """the same polynomial with the degree in t raised by one"""
    m = len(A) - 1
    return [[(Q(k, m + 1) * A[k - 1][l] if k else 0) + (Q(m + 1 - k, m + 1) * A[k][l] if k <= m else 0)
             for l in range(len(A[0]))] for k in range(m + 2)]


def elevate(A, m, n):
    """the same polynomial with degree (m, n)"""
    while len(A) - 1 < m:
        A = raise_t(A)
    A = swap(A)
    while len(A) - 1 < n:
        A = raise_t(A)
    return swap(A)


def d_t(A, width):
    m = len(A) - 1
    return [[m * (A[k + 1][l] - A[k][l]) / width for l in range(len(A[0]))] for k in range(m)]


def d_s(A, width):
    return swap(d_t(swap(A), width))


@lru_cache(None)
def product_weights(m, p):
    return [[Q(comb(m, i) * comb(p, k), comb(m + p, i + k)) for k in range(p + 1)] for i in range(m + 1)]


def multiply(A, B):
    m, n, p, q = len(A) - 1, len(A[0]) - 1, len(B) - 1, len(B[0]) - 1
    in_t, in_s = product_weights(m, p), product_weights(n, q)
    C = [[Q(0)] * (n + q + 1) for _ in range(m + p + 1)]
    for i in range(m + 1):
        for k in range(p + 1):
            for j in range(n + 1):
                a = in_t[i][k] * A[i][j]
                if a:
                    for l in range(q + 1):
                        C[i + k][j + l] += a * in_s[j][l] * B[k][l]
    return C


def halves(A):
    """the two halves in t (de Casteljau)"""
    left, right = [], []
    while A:
        left.append(A[0])
        right.append(A[-1])
        A = [[(a + b) / 2 for a, b in zip(A[k], A[k + 1])] for k in range(len(A) - 1)]
    return left, right[::-1]


# ---------------------------------------------------------------------------------------------------------------
# The data
# ---------------------------------------------------------------------------------------------------------------
class Metric:
    def __init__(self, data, flag=None):
        self.nt, self.ns, self.P = len(data["t"]) - 1, data["ns"], data["degree"]
        self.t = [Q(x, data["den"]) for x in data["t"]]
        self.s = [Q(j, self.ns) for j in range(self.ns + 1)]
        self.Z = [Q(x, data["R"]) for x in data["z"]]
        self.v = [Q(x, data["R"]) for x in data["v"]]
        self.d = [[Q(x, data["R"]) for x in copy] for copy in data["d"]]
        self.rows, self.columns = self.P * self.nt + 1, self.P * self.ns + 1            # control points of each d_c
        require(self.t[-1] == 0 and all(a < b for a, b in zip(self.t, self.t[1:])), "the knots in t must increase and end at 0")
        nodes = (self.nt + 1) * (self.ns + 1)
        require(len(self.Z) == len(self.v) == 4 * nodes and [len(c) for c in self.d] == 3 * [self.rows * self.columns], "wrong array sizes")
        middle = self.node(self.nt // 2, self.ns // 2)
        if flag == "--corrupt-z":
            self.Z[middle] -= Q(1, 100)
        if flag == "--corrupt-v":
            self.v[middle + 1] += Q(1, 2)
        if flag == "--corrupt-d":
            self.d[0][self.P * (self.nt // 2) * self.columns + self.P * (self.ns // 2)] += Q(1, 10)
        if flag == "--corrupt-glue":
            self.d[1][(self.rows - 1) * self.columns + self.P * (self.ns // 2)] += Q(1, 10)

    def node(self, i, j):
        """position of f, f_t, f_s, f_ts at the grid point (t_i, s_j)"""
        return 4 * (i * (self.ns + 1) + j)

    def control(self, copy, k, l):
        return self.d[copy][k * self.columns + l]

    def hermite_cell(self, f, i, j):
        """Bernstein coefficients, degree (3,3), of the bicubic Hermite function f on the cell (i, j)"""
        width_t, width_s = self.t[i + 1] - self.t[i], self.s[j + 1] - self.s[j]

        def along_t(b, k):
            """f (k = 0) or f_s (k = 2) on the edge s = s_{j+b}"""
            p, q = self.node(i, j + b) + k, self.node(i + 1, j + b) + k
            return [f[p], f[p] + width_t * f[p + 1] / 3, f[q] - width_t * f[q + 1] / 3, f[q]]

        f0, f1, g0, g1 = along_t(0, 0), along_t(1, 0), along_t(0, 2), along_t(1, 2)
        return [[f0[k], f0[k] + width_s * g0[k] / 3, f1[k] - width_s * g1[k] / 3, f1[k]] for k in range(4)]


def check_edges(m):
    """(T) and (G).  Returns tau."""
    require(m.t[0] <= -1, "(T): the tips must be small, t_0 <= -1")
    for j in range(m.ns + 1):                                      # a cubic with zero end slopes lies between its end values
        n = m.node(0, j)
        require(m.Z[n] == m.Z[0] and m.Z[n + 2] == 0 and m.Z[n + 1] <= 0 and m.Z[n + 3] == 0, "(T): Z on the tip line")
        require(m.v[n] == 0 and m.v[n + 2] == 0, "(T): v on the tip line")
    top, side = m.rows - 1, m.columns - 1
    require(all(m.control(0, 0, l) == 0 for l in range(m.columns)), "(G): d_1 = 0 on the tip line")
    require(all(m.control(0, top, l) == m.control(1, top, l) for l in range(m.columns)), "(G): d_1 = d_2 on the edge EO")
    require(all(m.control(1, k, side) == m.control(2, k, side) for k in range(m.rows)), "(G): d_2 = d_3 on the edge BO")
    tau = min([m.control(2, k, 0) for k in range(m.rows)] + [m.control(c, 0, l) for c in (1, 2) for l in range(m.columns)])
    require(tau > 0, "(G): d must be positive on the side BC and at the tip B")
    return tau


def check_cell(m, i, j):
    """(S) and (M) on the cell (i, j).  Returns the least slack in (S)."""
    width_t, width_s, s0, s1 = m.t[i + 1] - m.t[i], m.s[j + 1] - m.s[j], m.s[j], m.s[j + 1]
    Z, v = m.hermite_cell(m.Z, i, j), m.hermite_cell(m.v, i, j)
    s, three_plus_ss = [[s0, s1]], [[3 + s0 * s0, 3 + s0 * s1, 3 + s1 * s1]]
    Z_t, Z_s, v_s = d_t(Z, width_t), d_s(Z, width_s), d_s(v, width_s)

    def full(A):
        return elevate(A, 3, 3)

    L = combine((-1, full(d_t(Z_t, width_t))), (2, full(multiply(s, d_s(Z_t, width_s)))),
                (-1, multiply(three_plus_ss, d_s(Z_s, width_s))), (-2, multiply(s, Z_s)), (1, full(Z_t)))
    q1, q2 = combine((1, full(d_t(v, width_t))), (-1, multiply(s, v_s))), full(v_s)
    slack = min(l - a * a - 3 * b * b for l, a, b in zip(flat(L), flat(q1), flat(q2)))
    require(slack >= 0, f"(S) fails in the cell {i},{j} by {float(slack):.3g}")
    Z_t, Z_s4 = full(Z_t), full(Z_s)
    if j == 0:
        require(all(row[0] <= 0 for row in Z_s4), f"(M) on the edge AE, cell {i}")
    if j == m.ns - 1:
        require(all(4 * a[3] - b[3] >= 0 for a, b in zip(Z_s4, Z_t)), f"(M) on the edge AO, cell {i}")
    if i == m.nt - 1:
        one_plus = [[1 + s0 * s0 / 3, 1 + s0 * s1 / 3, 1 + s1 * s1 / 3]]
        edge = multiply(one_plus, combine((1, Z_t), (-1, multiply(s, Z_s))))[3]
        require(all(x + 2 >= 0 for x in edge), f"(M) on the edge EO, cell {j}")
    return slack


# ---------------------------------------------------------------------------------------------------------------
# (D) and the area.  On a piece put E = 6t + 2(Z - v), E_c the mean coefficient, x = E - E_c.  Then for all real x
#   e^x >= 1 + x + x^2/2 + x^3/6,   and   e^x <= 1 + x + x^2/2 + x^3/6 + e^{max(x,0)} x^4/24.
# ---------------------------------------------------------------------------------------------------------------
class Pieces:
    def __init__(self):
        self.kappa2, self.area, self.number = arb(0), arb(0), 0

    def add(self, Z, v, ds, box, depth=0):
        t0, t1, s0, s1 = box
        E = combine((6, elevate([[t0], [t1]], 3, 3)), (2, Z), (-2, v))
        E_c = sum(flat(E)) / 16
        x = [[e - E_c for e in row] for row in E]
        if max(flat(x)) - min(flat(x)) > E_RANGE:
            change_t = max(abs(x[3][l] - x[0][l]) for l in range(4))
            change_s = max(abs(row[3] - row[0]) for row in x)
            return self.cut(Z, v, ds, box, depth, change_t >= change_s)
        x2 = multiply(x, x)
        x3 = multiply(x2, x)
        cubic = combine((1, elevate([[Q(1)]], 9, 9)), (1, elevate(x, 9, 9)), (Q(1, 2), elevate(x2, 9, 9)), (Q(1, 6), x3))
        one_plus = [[1 + s0 * s0 / 3, 1 + s0 * s1 / 3, 1 + s1 * s1 / 3]]
        G = multiply(one_plus, one_plus)                           # (1 + s^2/3)^2
        low = multiply(G, cubic)                                   # low e^{E_c}/64 <= x^2 (length factor)^2
        require(min(flat(low)) > 0, "the lower bound of the length factor is not positive")
        e_c = arb(E_c).exp()
        bounds = [self.gradient_bound(d, box, low, e_c) for d in ds]
        now = max(1.0, float(self.kappa2))
        if depth < DEPTH and any(w > c * (1 + GAP) and float(64 * arb(w) / e_c) > now for w, c in bounds):
            return self.cut(Z, v, ds, box, depth + 1, depth % 2 == 1)
        for w, _ in bounds:
            self.kappa2 = self.kappa2.max(64 * arb(w) / e_c)
        remainder = arb((arb(max(max(flat(x)), Q(0))).exp() / 24).upper())
        self.area += arb((t1 - t0) * (s1 - s0)) * e_c * (mean(low) + remainder * mean(multiply(G, multiply(x2, x2))))
        self.number += 1

    def gradient_bound(self, d, box, low, e_c):
        """(w, value): N = (d_t - s d_s)^2 + 3 d_s^2 <= w low on the piece, and N/low takes the value at a corner"""
        t0, t1, s0, s1 = box
        P = len(d) - 1
        n1 = combine((1, elevate(d_t(d, t1 - t0), P, P)), (-1, multiply([[s0, s1]], d_s(d, s1 - s0))))
        n2 = elevate(d_s(d, s1 - s0), P, P)
        N = combine((1, multiply(n1, n1)), (3, multiply(n2, n2)))
        crude = max(flat(N)) / min(flat(low))
        if 64 * arb(crude) / e_c < 1:                              # kappa will be near 1, so this bound is good enough here
            return crude, crude
        degrees = max(2 * P, len(low) - 1), max(2 * P, len(low[0]) - 1)
        N, low = elevate(N, *degrees), elevate(low, *degrees)
        corner = max(N[k][l] / low[k][l] for k in (0, -1) for l in (0, -1))
        return max(a / b for a, b in zip(flat(N), flat(low))), corner

    def cut(self, Z, v, ds, box, depth, in_t):
        t0, t1, s0, s1 = box
        if in_t:
            parts = zip(halves(Z), halves(v), zip(*map(halves, ds)))
            boxes = (t0, (t0 + t1) / 2, s0, s1), ((t0 + t1) / 2, t1, s0, s1)
        else:
            def halves_s(A):
                return [swap(B) for B in halves(swap(A))]
            parts = zip(halves_s(Z), halves_s(v), zip(*map(halves_s, ds)))
            boxes = (t0, t1, s0, (s0 + s1) / 2), (t0, t1, (s0 + s1) / 2, s1)
        for (Z_part, v_part, d_part), part_box in zip(parts, boxes):
            self.add(Z_part, v_part, d_part, part_box, depth)


def mean(A):
    """the integral of the polynomial over the rectangle divided by the area of the rectangle"""
    return arb(sum(flat(A)) / (len(A) * len(A[0])))


def check_row(i):
    """All cells between t_i and t_{i+1}"""
    slack, pieces = [], Pieces()
    try:
        for j in range(METRIC.ns):
            slack.append(check_cell(METRIC, i, j))
            P = METRIC.P
            ds = [[[METRIC.control(c, P * i + k, P * j + l) for l in range(P + 1)] for k in range(P + 1)] for c in range(3)]
            pieces.add(METRIC.hermite_cell(METRIC.Z, i, j), METRIC.hermite_cell(METRIC.v, i, j), ds,
                       (METRIC.t[i], METRIC.t[i + 1], METRIC.s[j], METRIC.s[j + 1]))
    except ValueError as error:
        return str(error)
    ends = [x.mid().str(40, radius=False) for x in (pieces.kappa2.upper(), pieces.area.upper())]
    return slack, ends, pieces.number


def decimal(x, digits, up=False):
    """decimal string <= the ball x, or >= x if up; the rounding is exact"""
    man, exp = (x.upper() if up else x.lower()).man_exp()
    value = Q(man) * Q(2) ** int(exp) * 10**digits
    n = int(value.ceil() if up else value.floor())
    return f"{n // 10**digits}.{n % 10**digits:0{digits}d}"


def load(flag):
    global METRIC
    METRIC = Metric(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json"))), flag)


def main():
    flags = [a for a in sys.argv[1:] if a.startswith("-")]
    numbers = [a for a in sys.argv[1:] if not a.startswith("-")]
    if len(flags) > 1 or len(numbers) > 1 or set(flags) - set(FLAGS):
        raise SystemExit(__doc__)
    flag, workers = (flags or [None])[0], int((numbers or [4])[0])
    try:
        load(flag)
        tau = check_edges(METRIC)
    except ValueError as error:
        raise SystemExit(str(error))
    with Pool(workers, load, (flag,)) as pool:
        rows = pool.map(check_row, range(METRIC.nt), chunksize=1)
    failures = [row for row in rows if isinstance(row, str)]
    if failures:
        raise SystemExit(failures[0])
    if not any(x > 0 for row in rows for x in row[0]):
        raise SystemExit("NOT PROVED: (S) is not strict in any cell")
    up = arb("1 +/- 1e-35")                                        # covers the decimal conversion of the results of the workers
    kappa2, area = arb(0), arb(0)
    for _, (k, a), _ in rows:
        kappa2, area = kappa2.max(arb(k) * up), area + arb(a) * up
    sqrt3, x0 = arb(3).sqrt(), arb(METRIC.t[0]).exp() / 2
    tip = (2 * arb(METRIC.Z[0])).exp() * x0**6 * arb(Q(56, 45)) / (6 * sqrt3)
    area = 12 * (area / (64 * sqrt3) + tip)
    ratio = 4 * arb(tau) ** 2 / kappa2 / area
    print(f"proved: {METRIC.nt} x {METRIC.ns} cells, {sum(row[2] for row in rows)} pieces, "
          f"least slack in (S) about {float(min(x for row in rows for x in row[0])):.2e}")
    print(f"tau >= {decimal(arb(tau), 8)}, kappa <= {decimal(kappa2.sqrt(), 6, up=True)}, Area <= {decimal(area, 8, up=True)}")
    print(f"sup beta^2/Area >= {decimal(ratio, 9)}, so C* >= {decimal((16 * arb.pi() * ratio).sqrt(), 9)}")


if __name__ == "__main__":
    main()
