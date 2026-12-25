"""Does the equation (8.5) for psi/Theta^2 hold on vacuum solutions?

Method: random rational 2-jets at one point.  The second derivatives in one direction are
solved from the field equations, so the identity is tested on true solution jets.
Run: python3 twist_equation.py     (sympy only)
Not covered: inequalities, limits, boundary behaviour.

Vacuum, Lambda = (X, U) harmonic into the hyperbolic plane with weight W:
      div(W X^2 d(U/X^2)) = 2 W |dU|^2 U/X^2.
Control: the constant 3 instead of 2.
"""
import random
from sympy import Rational as Q, symbols, solve, diff, simplify

random.seed(20261225)
r, z = symbols("r z")
rq = lambda: Q(random.randint(-9, 9), random.randint(1, 7))

def jet(value=None):
    """Random quadratic polynomial; c[4] is the free r r coefficient."""
    c = [value if value is not None else rq()] + [rq() for _ in range(5)]
    return c

def poly(c):
    return c[0] + c[1]*r + c[2]*z + c[3]*r*z + c[4]*r**2/2 + c[5]*z**2/2

div = lambda w, u: diff(w*diff(u, r), r) + diff(w*diff(u, z), z)
dot = lambda u, v: diff(u, r)*diff(v, r) + diff(u, z)*diff(v, z)
at0 = lambda e: e.subs({r: 0, z: 0})

def check(corrupt=False):
    k1, k2 = symbols("k1 k2")
    cX, cU, cW = jet(Q(3, 2)), jet(), jet(Q(5, 3))
    cX[4], cU[4], cW[4] = k1, k2, -cW[5]              # W harmonic
    X, U, W = poly(cX), poly(cU), poly(cW)
    # harmonic map equations into (dX^2+dU^2)/X^2
    e1 = at0(div(W, X)*X - W*(dot(X, X) - dot(U, U)))
    e2 = at0(div(W, U)*X - 2*W*dot(X, U))
    s = solve([e1, e2], [k1, k2], dict=True)[0]
    p = U/X**2
    c = 3 if corrupt else 2
    return simplify(at0(div(W*X**2, p) - c*W*dot(U, U)*p).subs(s))

if __name__ == "__main__":
    vals = [check() for _ in range(5)]
    assert all(v == 0 for v in vals), vals
    assert all(check(corrupt=True) != 0 for _ in range(3)), "the control did not fail"
    print("the equation (8.5) for psi/Theta^2 holds on 5 random exact jets; the altered constant fails")
