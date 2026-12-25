"""Do the frame identities and the stress identity hold on solutions WITH pressure?

Random rational 2-jets of (W, f, om, t = e^tau, u, N) at one point.  The second r-derivatives of
f, om, t, u are solved from the certificate system (3.6), (3.7), with q = Lap W != 0.  Then, in exact arithmetic,
 (1) Delta_W u = -u(|vpi|^2 + 4|beta|^2);
 (2) the frame equations:  div(W al') = -W beta.vpi,  al' = alpha + dlnW/2,  div(W beta) = -W alpha.vpi,
     div(W vpi) = -W(2 theta.vpi + 4 alpha.beta),  div(W theta) = -W(|theta|^2 + |vpi|^2 + 4|beta|^2),
     d alpha = beta^vpi,  d beta = alpha^vpi,  d vpi = 4 alpha^beta;
 (3) with  Lap N = -lam - 4u al'.theta - 2u(|vpi - beta|^2 + 3|beta|^2)  the function
        4 E = W^ N^ - 4 W u (al'^ theta^ - beta^ vpi^),   v^ = v_z - i v_r,
     satisfies  2 dE/d(wbar) = (1/4)(q N^ - lam W^).
A run with a wrong coefficient in Lap N, and one with a wrong constant in d vpi, must fail.
Run: python3 stress_identity.py    (sympy, a few seconds)
Not covered: inequalities, limits, boundary terms.
"""
import random
from sympy import Rational as Q, symbols, solve, diff, I, expand

random.seed(11)
r, z = symbols("r z")
rq = lambda: Q(random.randint(-6, 6), random.randint(1, 5))
at0 = lambda e: e.subs({r: 0, z: 0})
grad = lambda v: (diff(v, r), diff(v, z))
dot = lambda a, b: a[0]*b[0] + a[1]*b[1]
div = lambda a: diff(a[0], r) + diff(a[1], z)
mul = lambda c, a: (c*a[0], c*a[1])
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
hat = lambda a: a[1] - I*a[0]

def jet(c0, c4=None):
    return c0 + rq()*r + rq()*z + rq()*r*z + (rq() if c4 is None else c4)*r**2/2 + rq()*z**2/2

def run(wrong=False, curv=4):
    k = symbols("k1:6")
    W = jet(Q(7, 4))
    f, om, t, u = jet(Q(3, 5), k[0]), jet(rq(), k[1]), jet(Q(5, 3), k[2]), jet(Q(4, 5), k[3])
    N = jet(rq(), k[4])
    q, lam = diff(W, r, 2) + diff(W, z, 2), rq()
    ch, sh = (t + 1/t)/2, (t - 1/t)/2
    h3 = W**3/f**2
    e1, e2 = -2*u*ch, -2*u*sh*f/W
    do, df = grad(om), grad(f)
    eqs = [div(mul(W/f, df)) - h3*dot(do, do) - q*(1 + ch),
           div(mul(h3, do)) - W/f*q*sh,
           div(mul(W, grad(e1))) - 2*h3*(dot(do, grad(e2)) - e1*dot(do, do)) + 2*q*u*sh**2,
           div(mul(h3, add(grad(e2), mul(-2*e1, do))))]
    sol = solve([at0(e) for e in eqs], k[:4], dict=True)[0]
    # frame: dX/S = -t(alpha+beta), dY/S = -(alpha-beta)/t
    s = 2*f/W
    X, Y = om + s/2, -om + s/2
    p, m = mul(-1/(t*s), grad(X)), mul(-t/s, grad(Y))
    al, be = mul(Q(1, 2), add(p, m)), mul(Q(1, 2), add(p, mul(-1, m)))
    th = mul(1/u, grad(u))
    vpi = add(mul(1/t, grad(t)), mul(2, add(mul(sh, al), mul(ch, be))))
    a1 = add(al, mul(1/(2*W), grad(W)))
    val = lambda e: expand(at0(e).subs(sol))
    r1 = val(div(mul(W, grad(u))) + W*u*(dot(vpi, vpi) + 4*dot(be, be)))
    wedge = lambda a, b: a[0]*b[1] - a[1]*b[0]
    curl = lambda a: diff(a[1], r) - diff(a[0], z)
    r2 = [val(e) for e in (
        div(mul(W, a1)) + W*dot(be, vpi), div(mul(W, be)) + W*dot(al, vpi),
        div(mul(W, vpi)) + W*(2*dot(th, vpi) + 4*dot(al, be)),
        div(mul(W, th)) + W*(dot(th, th) + dot(vpi, vpi) + 4*dot(be, be)),
        curl(al) - wedge(be, vpi), curl(be) - wedge(al, vpi), curl(vpi) - curv*wedge(al, be))]
    nb = add(vpi, mul(-1, be))
    c = 2 if wrong else 3
    lapN = -lam - 4*u*dot(a1, th) - 2*u*(dot(nb, nb) + c*dot(be, be))
    kN = solve(at0(diff(N, r, 2) + diff(N, z, 2) - lapN).subs(sol), k[4])[0]
    E4 = hat(grad(W))*hat(grad(N)) - 4*W*u*(hat(a1)*hat(th) - hat(be)*hat(vpi))
    # 2 d/dwbar = d_z + i d_r
    res = diff(E4, z) + I*diff(E4, r) - (q*hat(grad(N)) - lam*hat(grad(W)))
    return r1, *r2, expand(at0(res).subs(sol).subs(k[4], kN))

if __name__ == "__main__":
    for trial in range(4):
        out = run()
        assert all(e == 0 for e in out), out
    assert run(wrong=True)[-1] != 0, "the control did not fail"
    assert run(curv=2)[-2] != 0, "the control did not fail"
    print("(1), (2), (3) hold on 4 random exact jets with q != 0; the controls fail")
