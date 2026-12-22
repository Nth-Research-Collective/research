"""Checks for the explicit family of Section "The role of the hypotheses":
      g_m = -2 dz dW - W dz^2 + |dx - m x dz|^2,  z ~ z+1,  m = diag(m1, m2),  S = {W=-1},  N = {W=0, x=0}.
1. symbolic:  Ric = -(1/2)(m1(2 m1+1) + m2(2 m2+1)) dz^2,  nabla_z d_z = -(1/2) d_z on N (blueshift e^{1/2} per turn).
2. numeric:   null geodesics integrated from the geodesic equation agree with the closed formulas of the paper.
3. numeric:   I(U) = int d^2eta B^4 / (1+|eta_S|^2)^4 at (W=-U, x=0) grows like U^-(2-2m1-2m2), and is bounded for m>1/2.
4. numeric:   depth of rays that skim along the horizon (Remark on the trapped ray).
One core, a few seconds."""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np, sympy as sp

# ---- 1
W, z, x, y, m1, m2 = sp.symbols('W z x y m1 m2', real=True); X = [W, z, x, y]
dW, dz, dx, dy = [sp.Matrix([1 if i == j else 0 for i in range(4)]) for j in range(4)]
a, b = dx - m1*x*dz, dy - m2*y*dz
g = -(dz*dW.T + dW*dz.T) - W*dz*dz.T + a*a.T + b*b.T; gi = sp.simplify(g.inv())
G = [[[sp.expand(sum(gi[i, l]*(sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l])) for l in range(4))/2)
       for k in range(4)] for j in range(4)] for i in range(4)]
def ric(j, k):
    return sp.simplify(sum(sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k])
        + sum(G[i][i][l]*G[l][j][k] - G[i][k][l]*G[l][j][i] for l in range(4)) for i in range(4)))
R = sp.Matrix(4, 4, lambda j, k: ric(j, k))
E = sp.zeros(4, 4); E[1, 1] = -(m1*(2*m1+1) + m2*(2*m2+1))/2
assert sp.simplify(R - E) == sp.zeros(4, 4)
assert [sp.simplify(G[i][1][1].subs({W: 0, x: 0, y: 0})) for i in range(4)] == [0, -sp.Rational(1, 2), 0, 0]
print("1. Ric = -(m1(2m1+1)+m2(2m2+1))/2 dz^2 and nabla_z d_z = -d_z/2 on N: OK;  Ric_zz at m1=m2=-1/4:", E[1, 1].subs({m1: -sp.Rational(1, 4), m2: -sp.Rational(1, 4)}))

# ---- 2
Gf = sp.lambdify((W, z, x, y, m1, m2), G)
def rhs(s, mm):
    q, v = s[:4], s[4:]; C = np.array(Gf(*q, *mm), float); return np.concatenate([v, -np.einsum('ijk,j,k', C, v, v)])
rng = np.random.default_rng(1); worst = 0
for _ in range(12):
    mm = rng.uniform(-.45, 1, 2); U0 = rng.uniform(.01, .3); x0 = rng.uniform(-1, 1, 2); eta0 = rng.uniform(-.7, .7, 2)
    pz = 1.0; v = np.array([.5*pz*(U0 + eta0@eta0), pz, *(pz*(eta0 + mm*x0))])
    s = np.array([-U0, 0, *x0, *v]); h = -1e-3
    while s[0] > -1 and s[1] > -12:
        k1 = rhs(s, mm); k2 = rhs(s+h/2*k1, mm); k3 = rhs(s+h/2*k2, mm); k4 = rhs(s+h*k3, mm); s = s + h/6*(k1+2*k2+2*k3+k4)
        if s[5] < 1e-3: break
    zeta = -s[1]; nu = 2*mm + .5
    U = np.exp(zeta/2)*(U0 + .5*sum(e*e*(np.expm1(n*zeta)/n) for e, n in zip(eta0, nu)))
    eta = s[6:]/s[5] - mm*s[2:4]
    worst = max(worst, abs(U/(-s[0])-1), np.abs(eta/(eta0*np.exp((mm+.5)*zeta))-1).max(), abs(s[5]*np.exp(zeta/2)-1), abs(s[4]/(.5*s[5]*(U+eta@eta))-1))
print("2. geodesics against the closed formulas, largest relative difference: %.1e" % worst); assert worst < 1e-6

# ---- 3
def I(U, m1, m2, n=450):
    n1, n2 = 2*m1+.5, 2*m2+.5; l = np.linspace(np.log(1e-4*U**(.5+max(n1, n2, .1))), np.log(30), n); d = l[1]-l[0]
    e1, e2 = np.exp(2*l)[:, None], np.exp(2*l)[None, :]
    lo, hi = np.zeros((n, n)), np.full((n, n), 2*np.log(1/U)+1e-9)       # U_S = 1 is reached before zeta = 2 log(1/U)
    grow = lambda nu, k: np.expm1(nu*k)/nu if abs(nu) > 1e-9 else k
    for _ in range(44):
        k = .5*(lo+hi); past = np.exp(k/2)*(U + .5*(e1*grow(n1, k)+e2*grow(n2, k))) >= 1; hi = np.where(past, k, hi); lo = np.where(past, lo, k)
    k = .5*(lo+hi); eS = e1*np.exp((2*m1+1)*k) + e2*np.exp((2*m2+1)*k)
    return 4*(np.exp(2*k)/(1+eS)**4*np.sqrt(e1*e2)).sum()*d*d
print("3. local exponents p in I ~ U^-p for U = 1e-3 ... 1e-9")
Us = 10.0**-np.arange(3, 10)
r = np.sqrt(.5)
for name, a1, a2 in [("flat, m=0", 0, 0), ("null dust, m=-0.15", -.15, -.15), ("vacuum wave", (r*np.cos(.5)-.5)/2, (r*np.sin(.5)-.5)/2),
                     ("exotic, m=0.25", .25, .25), ("exotic, m=0.75", .75, .75), ("exotic, m=1", 1, 1)]:
    v = np.array([I(u, a1, a2) for u in Us]); p = -np.diff(np.log(v))/np.diff(np.log(Us)); pred = max(2-2*a1-2*a2, 0)
    print(f"   {name:20s} Ric_zz={-(a1*(2*a1+1)+a2*(2*a2+1))/2:7.3f}  ", " ".join(f"{q:6.3f}" for q in p), f"   predicted {pred:.3f}")
    assert abs(p[-1]-pred) < .03

# ---- 4   Remark "Why the trapped ray is needed": a ray through q on N (U=0) with small eta, followed back to |x|=1
def depth(eta, m):
    """integrate dx/dz = eta(z) + m x, dW/dz = (-W + eta^2)/2 back from (W,x)=(0,0) until |x|=1, step in log form"""
    nu = 2*m + .5; f = lambda k: abs(eta*np.exp(-m*k)*(-np.expm1(nu*k))/nu); lo, hi = 0., 600.
    for _ in range(200):
        k = .5*(lo+hi); lo, hi = (k, hi) if f(k) < 1 else (lo, k)
    return np.exp(lo/2)*eta**2*np.expm1(nu*lo)/(2*nu)
print("4. depth at |x|=1 of rays that reach N with small eta")
for m in (-.35, -.45):
    d = [depth(e, m) for e in (1e-6, 1e-8)]; q = np.log(d[1]/d[0])/np.log(1e-2)
    print(f"   m={m}: exponent {q:.4f}, predicted {2-1/(2*abs(m)):.4f}"); assert abs(q-(2-1/(2*abs(m)))) < .02
print("all checks passed")
