"""Exact checks (rational arithmetic) of the algebra used in Section 2.

1. The folding identities for K_xy and X_xy and the folded interaction (2.1), as identities of normal-ordered polynomials.
   Normal-ordered symbols commute, so equality of the polynomials proves the operator identity on all of Fock space.
2. The 4x4 matrices of c, s, m and N at a hard-core site, their nonnegativity, |m| <= N, and the disjoint supports of the hops.
"""
from fractions import Fraction as Fr
from itertools import product


class Q:
    """Numbers a + b sqrt2 + i (c + d sqrt2) with rational a, b, c, d."""
    __slots__ = ("v",)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = (Fr(a), Fr(b), Fr(c), Fr(d))

    def __add__(s, o):
        return Q(*[x + y for x, y in zip(s.v, o.v)])

    def __neg__(s):
        return Q(*[-x for x in s.v])

    def __sub__(s, o):
        return s + (-o)

    def __mul__(s, o):
        a, b, c, d = s.v
        e, f, g, h = o.v
        return Q(a * e + 2 * b * f - c * g - 2 * d * h, a * f + b * e - c * h - d * g,
                 a * g + 2 * b * h + c * e + 2 * d * f, a * h + b * g + c * f + d * e)

    def conj(s):
        a, b, c, d = s.v
        return Q(a, b, -c, -d)

    def __eq__(s, o):
        return s.v == o.v

    def zero(s):
        return not any(s.v)


I, ONE, R2I = Q(0, 0, 1), Q(1), Q(0, Fr(1, 2))         # i, 1, 1/sqrt2


# ---------- polynomials in commuting symbols: dict {exponent tuple: Q} ----------
class Poly:
    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if not v.zero()}

    def __add__(s, o):
        r = dict(s.d)
        for k, v in o.d.items():
            r[k] = r[k] + v if k in r else v
        return Poly(r)

    def __mul__(s, o):
        if isinstance(o, Q):
            return Poly({k: v * o for k, v in s.d.items()})
        r = {}
        for k, v in s.d.items():
            for l, w in o.d.items():
                m = tuple(a + b for a, b in zip(k, l))
                r[m] = r[m] + v * w if m in r else v * w
        return Poly(r)

    def __sub__(s, o):
        return s + o * Q(-1)

    def iszero(s):
        return not s.d


names = ["cx+", "sx+", "cy+", "sy+", "cx", "sx", "cy", "sy"]
sym = {n: Poly({tuple(int(m == n) for m in names): ONE}) for n in names}


def b(alpha, x):                                        # b_1 = (c + i s)/sqrt2, b_2 = (c - i s)/sqrt2
    return (sym["c" + x] + sym["s" + x] * (I if alpha == 1 else -I)) * R2I


def bd(alpha, x):
    return (sym["c" + x + "+"] + sym["s" + x + "+"] * (-I if alpha == 1 else I)) * R2I


c, s = lambda x: sym["c" + x], lambda x: sym["s" + x]
cd, sd = lambda x: sym["c" + x + "+"], lambda x: sym["s" + x + "+"]
half = Q(Fr(1, 2))

# the inverse relations are the definition of c and s in Section 2
assert ((b(1, "x") + b(2, "x")) * R2I - c("x")).iszero()
assert ((b(1, "x") - b(2, "x")) * (R2I * -I) - s("x")).iszero()
# K_xy and X_xy
assert (bd(1, "x") * b(1, "y") + bd(2, "x") * b(2, "y") - cd("x") * c("y") - sd("x") * s("y")).iszero()
assert (bd(1, "x") * b(2, "y") + bd(2, "x") * b(1, "y") - cd("x") * c("y") + sd("x") * s("y")).iszero()
# (2.1)
lhs = bd(1, "x") * bd(1, "x") * b(1, "x") * b(1, "x") + bd(2, "x") * bd(2, "x") * b(2, "x") * b(2, "x")
C2, S2, C2d, S2d = c("x") * c("x"), s("x") * s("x"), cd("x") * cd("x"), sd("x") * sd("x")
rhs = (C2d * C2 + S2d * S2 + cd("x") * c("x") * sd("x") * s("x") * Q(4)) * half - (C2d * S2 + S2d * C2) * half
assert (lhs - rhs).iszero()
print("folding identities for K, X and (2.1): exact")


# ---------- hard-core site: two copies, basis |n1 n2> -> |00>, |10>, |01>, |11> ----------
def mat(rows):
    return [[x if isinstance(x, Q) else Q(x) for x in r] for r in rows]


def mul(a, b_):
    return [[sum((a[i][k] * b_[k][j] for k in range(len(b_))), Q()) for j in range(len(b_[0]))] for i in range(len(a))]


def dag(a):
    return [[a[j][i].conj() for j in range(len(a))] for i in range(len(a[0]))]


def lin(p, a, q, b_):
    return [[p * x + q * y for x, y in zip(r, t)] for r, t in zip(a, b_)]


b1 = mat([[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]])
b2 = mat([[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]])
cc = lin(R2I, b1, R2I, b2)
ss = lin(R2I * -I, b1, R2I * I, b2)
vac = mat([[1], [0], [0], [0]])
V = [vac, mul(dag(cc), vac), mul(dag(ss), vac), mul(dag(b1), mul(dag(b2), vac))]     # |0>, |c>, |s>, |p>
W = [[V[j][i][0] for j in range(4)] for i in range(4)]                                # columns = folded basis
eye = [[ONE if i == j else Q() for j in range(4)] for i in range(4)]
assert mul(dag(W), W) == eye
fold = lambda a: mul(dag(W), mul(a, W))
E = lambda *ij: [[ONE if (i, j) in ij else Q() for j in range(4)] for i in range(4)]
assert fold(cc) == E((0, 1), (1, 3))
assert fold(ss) == E((0, 2), (2, 3))
m = fold(lin(ONE, mul(dag(b1), b2), ONE, mul(dag(b2), b1)))
assert m == lin(ONE, E((1, 1)), Q(-1), E((2, 2)))
N = fold(lin(ONE, mul(dag(b1), b1), ONE, mul(dag(b2), b2)))
assert N == [[Q([0, 1, 1, 2][i]) if i == j else Q() for j in range(4)] for i in range(4)]
print("hard-core matrices, nonnegativity and |m| <= N: exact")

# On a bond the elements of c+_x c_y, s+_x s_y, c+_y c_x, s+_y s_x have disjoint supports,
# and none of them is diagonal
C, S = [(0, 1), (1, 3)], [(0, 2), (2, 3)]               # (row, column) of the elements 1 of c and of s
hop = {}
for name, L_ in (("c", C), ("s", S)):
    for (r1, k1), (r2, k2) in product(L_, L_):
        for key in (((k1, r2), (r1, k2)), ((r1, k2), (k1, r2))):    # x gets the particle, or y gets it
            hop.setdefault(key, []).append(name)
assert all(len(v) == 1 for v in hop.values()) and all(k[0] != k[1] for k in hop)
dm = {0: 0, 1: 1, 2: -1, 3: 0}
assert {abs(dm[k[0][0]] + dm[k[0][1]] - dm[k[1][0]] - dm[k[1][1]]) for k in hop} == {0, 2}
print("bond hops: %d elements, disjoint supports, m_x + m_y changes by 0 or +-2: exact" % len(hop))

print("ALL EXACT CHECKS PASSED")
