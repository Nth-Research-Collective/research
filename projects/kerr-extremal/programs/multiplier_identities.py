"""Do the two identities of the multiplier argument (Section 12) hold on solutions WITH pressure?

Random rational 2-jets of (W, f, om, t = e^tau, u) at one point; the second r-derivatives of f, om, t, u
are solved from the certificate system (3.6), (3.7) with q = Lap W != 0.  With p = u cosh(tau), r = -u sinh(tau),
e = r f/W, h = W^3/f^2, in exact arithmetic:
 (1) the function Psi = Xi - 2(p + u), with Lap Xi from (5.3), satisfies
        Lap Psi = 2 dp.dlnf + (6h/W) dom.(p dom + de) + (2e/W) div(h dom);
 (2) the trace-free part of
        dW.(dp + du - dXi/2) - W dp.dlnf - h (p dom + de).dom        (symmetric products)
     is that of the stress tensor (5.8), times -2, for every value of dXi.
A wrong coefficient in (1), and one in (2), must fail.
Run: python3 multiplier_identities.py    (sympy, a few seconds)
Not covered: boundary terms, estimates, the existence of the multiplier.
"""
import random
from sympy import Rational as Q, symbols, solve, diff, I, simplify

random.seed(23)
r, z = symbols("r z")
rq = lambda: Q(random.randint(-6, 6), random.randint(1, 5))
at0 = lambda e: e.subs({r: 0, z: 0})
grad = lambda v: (diff(v, r), diff(v, z))
dot = lambda a, b: a[0]*b[0] + a[1]*b[1]
div = lambda a: diff(a[0], r) + diff(a[1], z)
mul = lambda c, a: (c*a[0], c*a[1])
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
hat = lambda a: a[1] - I*a[0]                       # v^ = v_z - i v_r
tracefree = lambda a, b: -hat(a)*hat(b)             # (a_r b_r - a_z b_z) + i(a_r b_z + a_z b_r)

def jet(c0):
    return c0 + rq()*r + rq()*z + rq()*r*z + rq()*z**2/2

def solution():
    """Jets of W, f, om, t, u with the four certificate equations true at the point."""
    k = symbols("k1:5")
    W = jet(Q(7, 4)) + rq()*r**2/2
    f, om, t, u = (jet(c) + k[i]*r**2/2 for i, c in enumerate((Q(3, 5), rq(), Q(5, 3), Q(4, 5))))
    ch, sh, q, h = (t + 1/t)/2, (t - 1/t)/2, diff(W, r, 2) + diff(W, z, 2), W**3/f**2
    e1, e2, do = -2*u*ch, -2*u*sh*f/W, grad(om)
    eqs = [div(mul(W/f, grad(f))) - h*dot(do, do) - q*(1 + ch),
           div(mul(h, do)) - W/f*q*sh,
           div(mul(W, grad(e1))) - 2*h*(dot(do, grad(e2)) - e1*dot(do, do)) + 2*q*u*sh**2,
           div(mul(h, add(grad(e2), mul(-2*e1, do))))]
    sol = solve([at0(e) for e in eqs], k, dict=True)[0]
    assert at0(q) != 0
    return [W] + [v.subs(sol) for v in (f, om, t, u)]

def residuals(c1=6, c2=1):
    W, f, om, t, u = solution()
    ch, sh, h, s = (t + 1/t)/2, (t - 1/t)/2, W**3/f**2, 2*f/W
    do, lnf, dW = grad(om), mul(1/f, grad(f)), grad(W)
    m1 = mul(-1/(t*s), grad(om + s/2))              # alpha + beta
    m2 = mul(-t/s, grad(-om + s/2))                 # alpha - beta
    al, be = mul(Q(1, 2), add(m1, m2)), mul(Q(1, 2), add(m1, mul(-1, m2)))
    th = mul(1/u, grad(u))
    vpi = add(mul(1/t, grad(t)), mul(2, add(mul(sh, al), mul(ch, be))))
    a1, nb = add(al, mul(1/(2*W), dW)), add(vpi, mul(-1, be))
    p, e = u*ch, -u*sh*f/W
    lap = lambda v: diff(v, r, 2) + diff(v, z, 2)
    lapXi = -4*u*dot(a1, th) - 2*u*(dot(nb, nb) + 3*dot(be, be))
    rhs = (2*dot(grad(p), lnf) + c1*h/W*dot(do, add(mul(p, do), grad(e)))
           + 2*e/W*div(mul(h, do)))
    one = at0(lapXi - 2*lap(p) - 2*lap(u) - rhs)
    dXi = (rq(), rq())
    T = (tracefree(dW, add(grad(p + u), mul(-Q(1, 2), dXi))) - W*tracefree(grad(p), lnf)
         - c2*h*tracefree(add(mul(p, do), grad(e)), do))
    E = hat(dW)*hat(dXi)/4 - W*u*(hat(a1)*hat(th) - hat(be)*hat(vpi))
    return simplify(one), simplify(at0(T - 2*E))     # T is minus the hat form

if __name__ == "__main__":
    for trial in range(4):
        assert residuals() == (0, 0)
    assert residuals(c1=5)[0] != 0, "the control did not fail"
    assert residuals(c2=2)[1] != 0, "the control did not fail"
    print("(1), (2) hold on 4 random exact jets with q != 0; the controls fail")
