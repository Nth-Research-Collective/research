"""Do Einstein's equations give the source terms a, b, q that the paper states?

Builds the metric  -N^2 dt^2 + w^2 (dphi - om dt)^2 + e^{2m}(drho^2 + dz^2)  with random
polynomial functions, computes its Einstein tensor at one point in exact arithmetic, and compares
   a = Delta_W x - 2|dx|^2/s,  b = Delta_W y - 2|dy|^2/s,  q = Lap W
with  (N/w) e^{2m} G(n+-phi^, n+-phi^)  and  e^{2m} W (G_11 + G_22) (unit frame).
Controls: the equation for a with the null vector of b, and the one for q with G_11 - G_22, must fail.
Run: python3 field_equations.py    (sympy, a few seconds)
Not covered: the sign conditions (D) on the matter.
"""
import random
from sympy import symbols, Rational as Q, Matrix, diff, simplify, S

random.seed(7)
t, ph, r, z = X = symbols("t phi r z")
rq = lambda lo=-5: Q(random.randint(lo, 5), random.randint(1, 4))
at0 = {r: 0, z: 0}

def poly(c0):
    return c0 + rq()*r + rq()*z + rq()*r*z + rq()*r**2 + rq()*z**2

def einstein(g):
    """Einstein tensor at r = z = 0 from the 2-jet of g (exact)."""
    gi = g.inv()
    G = [[[sum(gi[i, l]*(diff(g[l, j], X[k]) + diff(g[l, k], X[j]) - diff(g[j, k], X[l]))
           for l in range(4))/2 for k in range(4)] for j in range(4)] for i in range(4)]
    G0 = [[[e.subs(at0) for e in row] for row in m] for m in G]
    def ric(j, k):
        e = S(0)
        for i in range(4):
            e += diff(G[i][j][k], X[i]).subs(at0) - diff(G[i][j][i], X[k]).subs(at0)
            e += sum(G0[i][i][l]*G0[l][j][k] - G0[i][k][l]*G0[l][j][i] for l in range(4))
        return e
    R = Matrix(4, 4, lambda j, k: ric(j, k))
    g0, gi0 = g.subs(at0), gi.subs(at0)
    return R - (gi0*R).trace()*g0/2

for trial in range(3):
    N, w, om, m = poly(Q(3, 2)), poly(Q(4, 3)), poly(rq()), poly(S(0))
    E2 = Q(random.randint(2, 9), 7)              # the value of e^{2m} at the point
    e2m = E2*(1 + 2*m + 2*m**2)                  # e^{2m} to second order, m -> m + const
    g = Matrix([[-N**2 + w**2*om**2, -w**2*om, 0, 0], [-w**2*om, w**2, 0, 0],
                [0, 0, e2m, 0], [0, 0, 0, e2m]])
    E = einstein(g)
    W, x, y = N*w, om + N/w, -om + N/w
    s = x + y
    src = lambda u: ((diff(W*diff(u, r), r) + diff(W*diff(u, z), z))/W
                     - 2*(diff(u, r)**2 + diff(u, z)**2)/s).subs(at0)
    N0, w0, om0 = (e.subs(at0) for e in (N, w, om))
    for sign, u in ((1, x), (-1, y)):
        l = Matrix([1/N0, om0/N0 + sign/w0, 0, 0])   # n + sign * phi^
        assert simplify(src(u) - E2*N0/w0*(l.T*E*l)[0]) == 0
        lbad = Matrix([1/N0, om0/N0 - sign/w0, 0, 0])
        assert simplify(src(u) - E2*N0/w0*(lbad.T*E*lbad)[0]) != 0, "the control did not fail"
    q = (diff(W, r, 2) + diff(W, z, 2)).subs(at0)
    assert simplify(q - N0*w0*(E[2, 2] + E[3, 3])) == 0
    assert simplify(q - N0*w0*(E[2, 2] - E[3, 3])) != 0, "the control did not fail"
    print("trial", trial, ": a, b, q agree with the Einstein tensor; the controls fail")
