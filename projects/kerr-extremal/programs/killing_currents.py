"""Are the three Killing currents divergence free WITH pressure, with the coefficients in the paper?

Same exact solution jets as stress_identity.py.  For the Killing fields K = (1,-1), (x,y), (x^2,-y^2)
of the target dx dy/(x+y)^2 it computes k1, k2 and kap from <K,Vhat>, <K,Nhat> and dK, and checks
   dk1 = -k2 vpi + kap beta,  dk2 = -k1 vpi + kap alpha,  dkap = -4(k1 beta - k2 alpha),
   div[ W u (kap beta - k1 theta + k2 vpi) ] = 0.
Control: with the sign of the k2 vpi term reversed the divergence is not zero.
Run: python3 killing_currents.py   (sympy, a few seconds)
"""
import random
from sympy import Rational as Q, symbols, solve, expand
from stress_identity import r, z, at0, grad, dot, div, mul, add, jet, rq
from sympy import diff
random.seed(5)

def run():
    k = symbols("k1:5")
    W = jet(Q(7, 4))
    f, om, t, u = jet(Q(3, 5), k[0]), jet(rq(), k[1]), jet(Q(5, 3), k[2]), jet(Q(4, 5), k[3])
    q = diff(W, r, 2) + diff(W, z, 2)
    ch, sh, h3 = (t + 1/t)/2, (t - 1/t)/2, W**3/f**2
    e1, e2, do, df = -2*u*ch, -2*u*sh*f/W, grad(om), grad(f)
    eqs = [div(mul(W/f, df)) - h3*dot(do, do) - q*(1 + ch), div(mul(h3, do)) - W/f*q*sh,
           div(mul(W, grad(e1))) - 2*h3*(dot(do, grad(e2)) - e1*dot(do, do)) + 2*q*u*sh**2,
           div(mul(h3, add(grad(e2), mul(-2*e1, do))))]
    sol = solve([at0(e) for e in eqs], k, dict=True)[0]
    val = lambda e: expand(at0(e).subs(sol))
    s = 2*f/W
    x, y = om + s/2, -om + s/2
    p, m = mul(-1/(t*s), grad(x)), mul(-t/s, grad(y))
    al, be = mul(Q(1, 2), add(p, m)), mul(Q(1, 2), add(p, mul(-1, m)))
    th, vpi = mul(1/u, grad(u)), add(mul(1/t, grad(t)), mul(2, add(mul(sh, al), mul(ch, be))))
    ok, bad = [], []
    for K in ((1, -1), (x, y), (x**2, -y**2)):
        # <v,w> = (v^x w^y + v^y w^x)/(2 s^2), Vhat = -s(t, 1/t), Nhat = -s(t, -1/t)
        k1, k2 = -(K[0]/t + K[1]*t)/(2*s), -(K[0]/t - K[1]*t)/(2*s)
        # nabla_a K = kap (alpha_a Nhat + beta_a Vhat):  dK^x - 2 K^x dx/s = -kap t s (alpha + beta) = kap dx
        dKx = {1: 0, x: 1, x**2: 2*x}[K[0]]
        kap = dKx - 2*K[0]/s
        ok += [val(c) for c in add(add(grad(k1), mul(k2, vpi)), mul(-kap, be))]
        ok += [val(c) for c in add(add(grad(k2), mul(k1, vpi)), mul(-kap, al))]
        ok += [val(c) for c in add(grad(kap), mul(4, add(mul(k1, be), mul(-k2, al))))]
        cur = lambda sg: mul(W*u, add(add(mul(kap, be), mul(-k1, th)), mul(sg*k2, vpi)))
        ok.append(val(div(cur(1)))); bad.append(val(div(cur(-1))))
    return ok, bad

if __name__ == "__main__":
    for _ in range(3):
        ok, bad = run()
        assert all(e == 0 for e in ok), ok
        assert any(e != 0 for e in bad), "the control did not fail"
    print("Killing identities and div j_K = 0 hold on 3 random exact jets with q != 0; the control fails")
