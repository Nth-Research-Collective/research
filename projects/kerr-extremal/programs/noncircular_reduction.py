"""Do Einstein's equations give the reduced sources of Section 13 when the matter also moves meridionally?

Metric  h_ab (dx^a + A^a)(dx^b + A^b) + e^{2m}(drho^2 + dz^2),  a, b in {t, phi}, with random polynomial
h (from N, w, om), m and A.  In exact arithmetic, at one point where A = 0, with dA^a = F^a drho^dz, F_a = h_ab F^b:
 (1) a = (e^{2m}/W)[Ric(k+,k+) - e^{-4m}(F_a k+^a)^2/2],  the same for b with k-;
 (2) q = Lap W = e^{2m} W [G_11 + G_22 + e^{-4m} h^{ab} F_a F_b/2]  (unit frame);
 (3) d_rho(W e^{-2m} F_a) = -2 W e^{2m} R_a^z,   d_z(W e^{-2m} F_a) = 2 W e^{2m} R_a^rho.
Controls: (1) without the term in F, and (2) with the opposite sign of that term, must fail.
Run: python3 noncircular_reduction.py    (sympy, a few seconds)
Not covered: the sign conditions on the matter, regularity at the axis and the horizon.
"""
import random
from sympy import symbols, Rational as Q, Matrix, diff, simplify, eye, zeros, S

random.seed(5)
t, ph, r, z = X = symbols("t phi r z")
rq = lambda: Q(random.randint(-5, 5), random.randint(1, 4))
at0 = {r: 0, z: 0}

def poly(c0):
    return c0 + rq()*r + rq()*z + rq()*r*z + rq()*r**2 + rq()*z**2

def ricci(g):
    """Ricci tensor at r = z = 0 from the 2-jet of g (exact)."""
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
    return Matrix(4, 4, ric)

for trial, E2 in enumerate((Q(8, 7), Q(3, 5))):       # E2 is the value of e^{2m} at the point
    N, w, om, m = poly(Q(3, 2)), poly(Q(4, 3)), poly(rq()), poly(S(0))
    e2m = E2*(1 + 2*m + 2*m**2)
    h = Matrix([[-N**2 + w**2*om**2, -w**2*om], [-w**2*om, w**2]])
    A = Matrix(2, 2, lambda a, i: poly(S(0)))
    g = zeros(4, 4)
    g[:2, :2], g[:2, 2:], g[2:, :2], g[2:, 2:] = h, h*A, (h*A).T, A.T*h*A + e2m*eye(2)
    R, g0 = ricci(g), g.subs(at0)
    G = R - (g0.inv()*R).trace()*g0/2
    Fl = h*Matrix([diff(A[a, 1], r) - diff(A[a, 0], z) for a in range(2)])      # F_a
    F0, W, x, y = Fl.subs(at0), N*w, om + N/w, -om + N/w
    s, W0 = x + y, W.subs(at0)
    src = lambda u: ((diff(W*diff(u, r), r) + diff(W*diff(u, z), z))/W
                     - 2*(diff(u, r)**2 + diff(u, z)**2)/s).subs(at0)
    for u, k in ((x, Matrix([1, x.subs(at0)])), (y, Matrix([1, -y.subs(at0)]))):
        Rkk, Fk = (k.T*R[:2, :2]*k)[0], (F0.T*k)[0]
        assert simplify(src(u) - E2/W0*(Rkk - Fk**2/(2*E2**2))) == 0
        assert simplify(src(u) - E2/W0*Rkk) != 0, "the control did not fail"
    q, tr = (diff(W, r, 2) + diff(W, z, 2)).subs(at0), (G[2, 2] + G[3, 3])/E2
    hFF = (F0.T*h.subs(at0).inv()*F0)[0]
    assert simplify(q - E2*W0*(tr + hFF/(2*E2**2))) == 0
    assert simplify(q - E2*W0*(tr - hFF/(2*E2**2))) != 0, "the control did not fail"
    Rm = R*g0.inv()                                                          # R_a^mu
    for a in range(2):
        assert simplify(diff(W/e2m*Fl[a], r).subs(at0) + 2*W0*E2*Rm[a, 3]) == 0
        assert simplify(diff(W/e2m*Fl[a], z).subs(at0) - 2*W0*E2*Rm[a, 2]) == 0
    print("trial", trial, ": (1), (2), (3) hold; the controls fail")
