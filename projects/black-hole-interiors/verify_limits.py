#!/usr/bin/env python3
"""Exact checks for the filling without symmetry and for the limits on the core matter.
Python standard library only. Rational arithmetic, except where a line says float. Run: python3 verify_limits.py"""
import random, sys, time
from fractions import Fraction as F
T0 = time.time(); FAILS = []; COUNT = 0
def report(name, ok, extra=""):
    global COUNT; COUNT += 1
    print(("PASS  " if ok else "FAIL  ") + name + ("   " + extra if extra else ""))
    if not ok: FAILS.append(name)
rng = random.Random(20261223)
rnd = lambda: F(rng.randint(-21, 21), 7)
R4, R3 = range(4), range(3)

def inv(m):
    n = len(m); a = [list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(m)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0); a[c], a[p] = a[p], a[c]
        d = a[c][c]; a[c] = [x/d for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                k = a[r][c]; a[r] = [x-k*y for x, y in zip(a[r], a[c])]
    return [r[n:] for r in a]

class Jet:
    """Second-order jet in the coordinates 1,2,3 at a point: value, gradient, Hessian. Nothing depends on t."""
    def __init__(s, v, g=None, h=None):
        s.v = F(v); s.g = g or [F(0)]*3; s.h = h or [[F(0)]*3 for _ in R3]
    def __add__(s, o):
        o = o if isinstance(o, Jet) else Jet(o)
        return Jet(s.v+o.v, [a+b for a, b in zip(s.g, o.g)], [[s.h[i][j]+o.h[i][j] for j in R3] for i in R3])
    __radd__ = __add__
    def __neg__(s): return s*F(-1)
    def __sub__(s, o): return s + (-o if isinstance(o, Jet) else Jet(-F(o)))
    def __mul__(s, o):
        o = o if isinstance(o, Jet) else Jet(o)
        return Jet(s.v*o.v, [s.v*b+a*o.v for a, b in zip(s.g, o.g)],
                   [[s.v*o.h[i][j]+s.g[i]*o.g[j]+s.g[j]*o.g[i]+s.h[i][j]*o.v for j in R3] for i in R3])
    __rmul__ = __mul__
    def rec(s):
        r = 1/s.v
        return Jet(r, [-r*r*a for a in s.g], [[2*r**3*s.g[i]*s.g[j]-r*r*s.h[i][j] for j in R3] for i in R3])
    def __truediv__(s, o): return s*(o.rec() if isinstance(o, Jet) else Jet(1/F(o)))

def rj(v=None, dep=(0, 1, 2)):
    g = [rnd() if i in dep else F(0) for i in R3]; h = [[F(0)]*3 for _ in R3]
    for i in dep:
        for j in dep:
            if i <= j: h[i][j] = h[j][i] = rnd()
    return Jet(rnd() if v is None else v, g, h)

def ricci(G):
    """Ricci tensor of a 4x4 matrix of jets, index 0 = t, by the textbook formula."""
    g = [[G[a][b].v for b in R4] for a in R4]; gi = inv(g)
    d = lambda k, a, b: F(0) if k == 0 else G[a][b].g[k-1]
    dd = lambda k, l, a, b: F(0) if 0 in (k, l) else G[a][b].h[k-1][l-1]
    low = [[[(d(b, a, c)+d(c, a, b)-d(a, b, c))/2 for c in R4] for b in R4] for a in R4]
    dlow = lambda k, a, b, c: (dd(k, b, a, c)+dd(k, c, a, b)-dd(k, a, b, c))/2
    Ga = [[[sum(gi[a][e]*low[e][b][c] for e in R4) for c in R4] for b in R4] for a in R4]
    dgi = [[[-sum(gi[a][p]*d(k, p, q)*gi[q][b] for p in R4 for q in R4) for b in R4] for a in R4] for k in R4]
    dGa = lambda k, a, b, c: sum(dgi[k][a][e]*low[e][b][c]+gi[a][e]*dlow(k, e, b, c) for e in R4)
    return g, gi, [[sum(dGa(a, a, b, c)-dGa(c, a, a, b)+sum(Ga[a][a][e]*Ga[e][b][c]-Ga[a][c][e]*Ga[e][a][b]
                    for e in R4) for a in R4) for c in R4] for b in R4]

def stationary(f, w, h):
    f2 = f*f; G = [[None]*4 for _ in R4]; G[0][0] = -f2
    for i in R3:
        G[0][i+1] = G[i+1][0] = -(f2*w[i])
        for j in R3: G[i+1][j+1] = h[i][j]-f2*w[i]*w[j]
    return G
def hor(Rc, w):  # components R(e_i,e_j), R(d_t,e_j), R(d_t,d_t) with e_i = d_i - w_i d_t
    wi = [x.v for x in w]
    return (Rc[0][0], [Rc[0][j+1]-wi[j]*Rc[0][0] for j in R3],
            [[Rc[i+1][j+1]-wi[i]*Rc[0][j+1]-wi[j]*Rc[0][i+1]+wi[i]*wi[j]*Rc[0][0] for j in R3] for i in R3])
EPS = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}

print("1. Circular metrics: the lapse equation and the Kerr-Newman lapse")
ok = True
for _ in range(6):
    e2 = rj(F(rng.randint(1, 9), 2), (0, 1)); N2 = rj(F(rng.randint(1, 9), 2), (0, 1)); X = rj(F(rng.randint(1, 9), 2), (0, 1))
    om = rj(None, (0, 1)); Z = Jet(0)               # g = -N^2 dt^2 + X (dphi + om dt)^2 + e2 (dx^2 + dy^2)
    g, gi, Rc = ricci([[X*om*om-N2, Z, Z, X*om], [Z, e2, Z, Z], [Z, Z, e2, Z], [X*om, Z, Z, X]])
    n2 = (Rc[0][0]-2*om.v*Rc[0][3]+om.v**2*Rc[3][3])/N2.v                                  # Ric(n,n)
    K2 = X.v*sum(x*x for x in om.g)/e2.v/(2*N2.v)                                          # |K|^2
    # D^2 N / N on the slice: with l = log N^2, D^2 N/N = lap l/2 + |dl|^2/4 + <dl, dX>/(4X), slice metric e2(dx^2+dy^2)+X dphi^2
    dl = [x/N2.v for x in N2.g]; lap = sum(N2.h[i][i]/N2.v-dl[i]**2 for i in (0, 1))
    D2 = (lap/2+sum(x*x for x in dl)/4+sum(dl[i]*X.g[i] for i in (0, 1))/(4*X.v))/e2.v
    ok &= D2 == n2+K2 and all(Rc[a][i] == 0 for a in (0, 3) for i in (1, 2))
report("D^2 N = N (Ric(n,n) + |K|^2), 6 random circular jets, brute-force Ricci", ok)
ok = True
for _ in range(200):
    M, a, Q2, r, s2 = F(rng.randint(1, 9), 4), F(rng.randint(-9, 9), 5), F(rng.randint(0, 9), 7), F(rng.randint(-40, 40), 9), F(rng.randint(0, 10), 10)
    D = r*r-2*M*r+a*a+Q2; S = r*r+a*a*(1-s2); A = (r*r+a*a)**2-a*a*D*s2
    ok &= A-S*D == (r*r+a*a)*(2*M*r-Q2)
    ok &= (r*r+a*a)**2-a*a*D == r**4+a*a*r*r+2*M*a*a*r-a*a*Q2
    if S:                                           # g_phiphi and the determinant from the two-square form of the metric
        gtt, gtp, gpp = (-D+a*a*s2)/S, (D*a*s2-s2*(r*r+a*a)*a)/S, (-D*a*a*s2*s2+s2*(r*r+a*a)**2)/S
        ok &= gpp == A*s2/S and gtt*gpp-gtp**2 == -D*s2
report("Kerr-Newman: g_phiphi = A sin^2/Sigma, N^2 = Sigma Delta/A, A - Sigma Delta = (r^2+a^2)(2Mr-Q^2), 200 points", ok)

print("2. Twist without momentum density (exact twist), and contraction")
def omega_jet(Fv, dF):  # one-form with d omega = F to first order: w_i = F_ji x_j/2 + d_k F_ji x_j x_k/3
    return [Jet(0, [Fv[j][i]/2 for j in R3], [[(dF[k][j][i]+dF[j][k][i])/3 for k in R3] for j in R3]) for i in R3]
ok1 = ok2 = True
for _ in range(5):
    f = rj(F(rng.randint(1, 9), 2)); lam = rj(F(rng.randint(1, 9), 2)); u = rj()
    # flat h: make u harmonic for f^-6 h, i.e. lap u = 3 <df,du>/f
    u.h[2][2] = 3*sum(f.g[i]*u.g[i] for i in R3)/f.v-u.h[0][0]-u.h[1][1]
    fi3 = (f*f*f).rec(); B = [fi3.v*u.g[i] for i in R3]
    dB = [[fi3.g[k]*u.g[i]+fi3.v*u.h[i][k] for i in R3] for k in R3]
    form = lambda b: [[sum(EPS.get((i, j, k), 0)*b[k] for k in R3) for j in R3] for i in R3]
    w = omega_jet(form(B), [form(dB[k]) for k in R3]); one, zero = Jet(1), Jet(0)
    flat = [[one if i == j else zero for j in R3] for i in R3]
    R00, R0, _ = hor(ricci(stationary(f, w, flat))[2], w)
    ok1 &= all(x == 0 for x in R0) and sum(dB[i][i] for i in R3) == 0
    # the same twist with h = lam^2 flat: R_0j (unit frame) * lam^4 = |curl(f^3 B/lam)| lam^2/(2 f^2) = |d lam x f^3 B|/(2 f^2)
    con = [[lam*lam if i == j else zero for j in R3] for i in R3]
    R00, R0, _ = hor(ricci(stationary(f, w, con))[2], w)
    f3B = [f.v**3*b for b in B]
    cr = [sum(EPS.get((i, j, k), 0)*lam.g[j]*f3B[k] for j in R3 for k in R3) for i in R3]
    mine = [R0[i]/(f.v*lam.v)*lam.v**4 for i in R3]; want = [x/(2*f.v**2) for x in cr]
    ok2 &= mine == want or mine == [-x for x in want]
report("d omega = f^-3 *du with u harmonic for f^-6 h: R_0j = 0, 5 random jets", ok1)
report("contracted metric lam^2 h: lam^4 R_0j = |d lam x f^3 B|/(2f^2), 5 random jets", ok2)
ok = True
for _ in range(5):
    f = rj(F(rng.randint(1, 9), 2)); w = [rj() for _ in R3]; one, zero = Jet(1), Jet(0); l0 = F(rng.randint(1, 9), 10)
    st = [[one if i == j else zero for j in R3] for i in R3]; sc = [[one*l0*l0 if i == j else zero for j in R3] for i in R3]
    A, B_ = hor(ricci(stationary(f, w, st))[2], w), hor(ricci(stationary(f, w, sc))[2], w)
    z = [zero]*3; A0, B0 = hor(ricci(stationary(f, z, st))[2], z), hor(ricci(stationary(f, z, sc))[2], z)
    ok &= l0**4*(B_[0]-B0[0]) == A[0]-A0[0] and l0**2*B0[0] == A0[0]
    ok &= all(l0**2*(B_[2][i][j]-B0[2][i][j]) == A[2][i][j]-A0[2][i][j] and B0[2][i][j] == A0[2][i][j] for i in R3 for j in R3)
report("constant contraction: static part scales as lam^-2, twist part as lam^-4 in unit frames", ok)

print("3. Komar flux in the Kerr metric (exact)")
class Dual:
    """Polynomial-type first-order jet in (r, x), x = cos(theta)."""
    def __init__(s, v, a=0, b=0): s.v, s.a, s.b = F(v), F(a), F(b)
    def __add__(s, o): o = o if isinstance(o, Dual) else Dual(o); return Dual(s.v+o.v, s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __mul__(s, o): o = o if isinstance(o, Dual) else Dual(o); return Dual(s.v*o.v, s.a*o.v+s.v*o.a, s.b*o.v+s.v*o.b)
    __rmul__ = __mul__
    def __neg__(s): return s*-1
    def __sub__(s, o): return s+(-o if isinstance(o, Dual) else -F(o))
    def __rsub__(s, o): return (-s)+o
    def __truediv__(s, o): return s*Dual(1/o.v, -o.a/o.v**2, -o.b/o.v**2)
ok = okf = True; n = 0
while n < 40:
    M, a, r0, x0 = F(rng.randint(-9, 9), 4), F(rng.randint(1, 9), 5), F(rng.randint(-30, 30), 10), F(rng.randint(-9, 9), 10)
    D = r0*r0-2*M*r0+a*a; S0 = r0*r0+a*a*x0*x0
    if S0 == 0 or D == 0 or r0 == 0: continue
    n += 1; r, x = Dual(r0, 1, 0), Dual(x0, 0, 1); S = r*r+a*a*x*x; s2 = 1-x*x; k = 2*M*r/S
    g = [[k-1, -(k*a*s2)], [-(k*a*s2), s2*(r*r+a*a+k*a*a*s2)]]
    det = g[0][0].v*g[1][1].v-g[0][1].v**2; gt = [g[1][1].v/det, -g[0][1].v/det]
    ok &= det == -D*s2.v
    Psi = [2*M*x*(r*r+a*a)/S, -2*M*a*x*(2+s2*(r*r+a*a)/S)]
    for b in (0, 1):
        ok &= D*sum(gt[c]*g[c][b].a for c in (0, 1)) == Psi[b].b
        ok &= -s2.v*sum(gt[c]*g[c][b].b for c in (0, 1)) == Psi[b].a
report("W g^{tc} grad g_cb is the rotated gradient of Psi_b, b = t, phi, at 40 random points (r of both signs, M of both signs)", ok)
ok = True
for _ in range(50):  # f, alpha, W and one derivative of each: (W/f) f' + f^4 alpha alpha'/(2W) = W g^{tc} g_ct'/2
    f, al, W, df, da, dW = [F(rng.randint(1, 20), 7) for _ in range(6)]
    gtp, gpp = -f*f*al, W*W/f**2-f*f*al*al; det = -f*f*gpp-gtp**2
    lhs = W/f*df+f**4*al*da/(2*W); rhs = W*(gpp/det*(-2*f*df)-gtp/det*(-2*f*df*al-f*f*da))/2
    ok &= lhs == rhs and det == -W*W
report("the boundary term equals W g^{tc} d g(d_c,K)/2", ok)

print("4. No rigid body: the inequality for the ball")
ok = True
for _ in range(200):
    M, a, r = [F(rng.randint(1, 99), 20) for _ in range(3)]
    ok &= (r*r-2*M*r+a*a)-(a-r*r/a)**2 == r*(3*r-2*M-r**3/a**2)
report("Delta-(a-r^2/a)^2 = r(3r-2M-r^3/a^2), 200 random points", ok)
seen = bad = 0
for i in range(1, 40):
    for j in range(1, 60):
        a, M = F(i, 40), F(1); r = a*F(j, 60); D = r*r-2*M*r+a*a
        if D <= 0 or r >= M: continue
        for k in range(-60, 61):
            x = F(k, 20)
            if D*(1-x)**2 > ((r*r+a*a)*x/a-a)**2: seen += 1; bad += 1-2*x >= 0
report("grid search: whenever K is timelike on the equator of r=r0<r_-, M-2 Omega J < 0", seen > 0 and bad == 0, f"{seen} timelike cases, {bad} exceptions")

print("5. The extremal shell: charged dust, flat inside, Reissner-Nordstrom with Q^2=M^2 outside")
ok = True
for _ in range(200):
    m, d, e = [F(rng.randint(1, 99), 20) for _ in range(3)]; M = m+d; R0 = (M+m)/2; R = R0+e
    b_in = lambda R: (M-(M*M-m*m)/(2*R))/m
    b_out = lambda R: b_in(R)-m/R
    f_out = lambda R: (1-M/R)**2
    ok &= b_in(R0) == 1 and b_in(R) > 1 and 0 < R0 < M  # turning point behind the horizon r=M, motion for R>R0
    ok &= all(b_out(r)**2 == f_out(r)+b_in(r)**2-1 and b_out(r) > 0 for r in (R0, R))  # junction, normal points to larger r
report("turning point (M+m)/2 < M, junction condition, beta_out > 0, 200 random shells", ok)

print("-"*78); print(f"{COUNT} checks, {len(FAILS)} failed, {time.time()-T0:.1f} s"); sys.exit(bool(FAILS))
