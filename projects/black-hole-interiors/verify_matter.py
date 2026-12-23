"""Checks for the matter law of the core (Section "A matter law for the core"). Python standard library only.
Part A is exact rational arithmetic. Part B is a floating-point test of the conservation laws that does not use their proof:
the body is reconstructed point by point from the Ricci tensor and the Maxwell current of metrics whose only symmetry is d_t,
and the divergence of each current is then computed by finite differences."""
import math, random, sys, time
from fractions import Fraction as Fr
from itertools import product
T0_ = time.time(); COUNT = 0; FAILS = []
def report(name, ok, extra=""):
    global COUNT; COUNT += 1
    if not ok: FAILS.append(name)
    print(("ok    " if ok else "FAIL  ") + name + (("  " + extra) if extra else ""))
rng = random.Random(20261223); R4 = range(4); r3 = range(3)
q_ = lambda a=5, b=7: Fr(rng.randint(-a*b, a*b), b)
ETA = [[Fr((i == j)*(-1 if i == 0 else 1)) for j in R4] for i in R4]
def rand_pd():
    A = [[q_(2) for _ in r3] for _ in r3]
    return [[sum(A[i][k]*A[j][k] for k in r3) + (Fr(1, 3) if i == j else 0) for j in r3] for i in r3]
def E12(S):
    e1 = sum(S[i][i] for i in r3); return e1, (e1*e1 - sum(S[i][j]*S[j][i] for i in r3 for j in r3))/2
def cof(S):
    e1, e2 = E12(S); return [[sum(S[i][k]*S[k][j] for k in r3) - e1*S[i][j] + (e2 if i == j else 0) for j in r3] for i in r3]
def Lmat(S):
    e2 = E12(S)[1]; C = cof(S); return [[(e2 if i == j else 0) + 2*(S[i][j]-C[i][j]) for j in r3] for i in r3]
def lagr(gi, k, ps, ws):                       # matter Lagrangian as a function of the inverse metric
    w = sum(ws); M = [[sum(gi[a][c]*k[c][b] for c in R4) for b in R4] for a in R4]
    e1 = sum(M[a][a] for a in R4); e2 = (e1*e1 - sum(M[a][b]*M[b][a] for a in R4 for b in R4))/2
    return -w*(e1+e2) - sum(wi*sum(gi[a][b]*p[a]*p[b] for a in R4 for b in R4) for wi, p in zip(ws, ps))/2
def Tmat(k, ps, ws):
    w = sum(ws); e1 = sum(k[i][i] for i in R4) + 0*w; e1 = sum(ETA[i][i]*k[i][i] for i in R4)
    kk = [[sum(k[a][c]*ETA[c][c]*k[c][b] for c in R4) for b in R4] for a in R4]
    e2 = (e1*e1 - sum(kk[a][a]*ETA[a][a] for a in R4))/2
    n2 = [sum(ETA[a][a]*p[a]*p[a] for a in R4) for p in ps]
    return [[w*(2*(1+e1)*k[a][b] - 2*kk[a][b] - (e1+e2)*ETA[a][b]) + sum(wi*(p[a]*p[b] - n*ETA[a][b]/2) for wi, p, n in zip(ws, ps, n2))
             for b in R4] for a in R4]
print("A. Exact algebra")
ok1 = ok2 = ok3 = ok4 = True
for _ in range(25):
    S = rand_pd(); k = [[S[i-1][j-1] if i and j else Fr(0) for j in R4] for i in R4]
    ps = [[-abs(q_(1))-Fr(1, 9)] + [q_(1) for _ in r3] for _ in range(2)]; ws = [abs(q_(2))+Fr(1, 5) for _ in range(2)]
    T_ = Tmat(k, ps, ws); L0 = lagr(ETA, k, ps, ws); h = Fr(1, 1000)
    for a in R4:                               # the Lagrangian is quadratic in g^{-1}: central differences are exact
        for b in range(a, 4):
            P = [r[:] for r in ETA]; Q = [r[:] for r in ETA]
            for M, s in ((P, h), (Q, -h)):
                M[a][b] += s
                if a != b: M[b][a] += s
            d = (lagr(P, k, ps, ws) - lagr(Q, k, ps, ws))/(2*h)/(1 if a == b else 2)
            ok1 &= T_[a][b] == -2*d + L0*ETA[a][b]
    tr = sum(ETA[a][a]*T_[a][a] for a in R4); w = sum(ws); e2 = E12(S)[1]; L = Lmat(S)
    Rh = [[T_[a][b] - tr*ETA[a][b]/2 for b in R4] for a in R4]
    ok2 &= Rh[0][0] == w*e2 + sum(wi*p[0]**2 for wi, p in zip(ws, ps))
    ok2 &= all(Rh[0][i+1] == sum(wi*p[0]*p[i+1] for wi, p in zip(ws, ps)) for i in r3)
    ok2 &= all(Rh[i+1][j+1] == w*L[i][j] + sum(wi*p[i+1]*p[j+1] for wi, p in zip(ws, ps)) for i in r3 for j in r3)
    for _ in range(12):                        # SEC and DEC on causal vectors
        vs = []
        for _ in range(2):
            v = [q_(3) for _ in r3]; m = sum(abs(x) for x in v); vs.append([m + abs(q_(1))*rng.choice((0, 1))] + v)
        v, u = vs
        ok3 &= sum(Rh[a][b]*v[a]*v[b] for a in R4 for b in R4) >= 0 and sum(T_[a][b]*v[a]*u[b] for a in R4 for b in R4) >= 0
    # principal symbol: b^A -> b^A + s xi^A l, coefficient of s^2 in E_1 + E_2
    b = [[Fr(0)] + [q_(2) for _ in r3] for _ in r3]; xi = [q_(2) for _ in r3]; l = [q_(2) for _ in R4]
    ip = lambda x, y: sum(ETA[a][a]*x[a]*y[a] for a in R4)
    def EE(s):
        B = [[b[A][a] + s*xi[A]*l[a] for a in R4] for A in r3]; G = [[ip(B[A], B[C]) for C in r3] for A in r3]; e1, e2 = E12(G); return e1+e2
    # E_1+E_2 is a polynomial of degree <= 4 in s; its s^2 coefficient from five values
    f = [EE(Fr(s)) for s in (-2, -1, 0, 1, 2)]; c2 = (-f[0] + 16*f[1] - 30*f[2] + 16*f[3] - f[4])/24
    cAB = [[xi[A]*b[C][a] - xi[C]*b[A][a] for a in R4] for A in r3 for C in r3 if A < C]
    lv2 = sum(x*x for x in l[1:]); M = sum(x*x for x in xi) + sum(ip(c, c) for c in cAB)
    P = lv2*M - sum(sum(l[i]*c[i] for i in (1, 2, 3))**2 for c in cAB)
    ok4 &= c2 == -l[0]**2*M + P and lv2*sum(x*x for x in xi) <= P <= lv2*M
report("stress tensor from the variation of the Lagrangian", ok1); report("trace-reversed equations (match)", ok2)
report("SEC and DEC of the matter law, 300 pairs of causal vectors", ok3); report("principal symbol and bounds for the characteristic speeds", ok4)
okp = okd = True
def Phi(S, c): e2 = E12(S)[1]; L = Lmat(S); return [[L[i][j]/(e2+c) for j in r3] for i in r3]
def rho(x, c): return 1 + (2*(1-x*x) - c*(1+1/x))/(x*x+2*x)
IDX6 = [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
def det_(A):
    A = [r[:] for r in A]; d = Fr(1); n = len(A)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i]), None)
        if p is None: return Fr(0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i+1, n):
            t = A[r][i]/A[i][i]; A[r] = [u-t*v for u, v in zip(A[r], A[i])]
    return d
class Du:                                      # dual numbers for exact derivatives
    def __init__(s, a, b=0): s.a, s.b = Fr(a), Fr(b)
    def _c(s, o): return o if isinstance(o, Du) else Du(o)
    def __add__(s, o): o = s._c(o); return Du(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return Du(-s.a, -s.b)
    def __sub__(s, o): return s + (-s._c(o))
    def __rsub__(s, o): return s._c(o) - s
    def __mul__(s, o): o = s._c(o); return Du(s.a*o.a, s.a*o.b+s.b*o.a)
    __rmul__ = __mul__
    def __truediv__(s, o): o = s._c(o); return Du(s.a/o.a, (s.b*o.a-s.a*o.b)/(o.a*o.a))
    def __rtruediv__(s, o): return s._c(o)/s
for c in (Fr(0), Fr(1, 64), Fr(1, 16)):
    okp &= rho(Fr(3, 4), c) > 1 and rho(Fr(3), c) < 0
    for n in range(0, 28):
        x = Fr(3, 4) + Fr(n, 12); d = x*x+2*x; Sx = [[Fr(0)]*3 for _ in r3]; Sx[0][0] = 1-c/(2*x); Sx[1][1] = Sx[2][2] = x
        F0 = Phi(Sx, c); okp &= F0 == [[rho(x, c), 0, 0], [0, 1, 0], [0, 0, 1]] and Sx[0][0] > 0
        rd = rho(Du(x, 1), c).b; okp &= d*d*rd == -4*(x*x+x+1) + c*(2*x+5+4/x) and rd < 0
        J = []
        for a, b_ in IDX6:
            S = [[Du(Sx[i][j], int((i, j) in ((a, b_), (b_, a)))) for j in r3] for i in r3]
            R = Phi(S, c); J.append([R[i][j].b for i, j in IDX6])
        okd &= det_(J) != 0 and J[3][3] == 2*(1+x)/d and J[5][5] == 2*(1+Sx[0][0])/d
report("the curve S_x, the function rho and its derivative", okp); report("the derivative of Phi is invertible on the curve (exact 6x6 determinants)", okd)
okv = True
for _ in range(50):
    a, r0, Q = q_(3), abs(q_(3))+Fr(1, 11), q_(3); vals = set()
    for x in (Fr(0), Fr(1, 3), Fr(2, 3), Fr(1)):  # x = cos^2
        Sg = r0*r0+a*a*x; vals.add(-Q*r0/Sg*(1-a*a/(r0*r0+a*a)*(1-x)))
    okv &= vals == {-Q*r0/(r0*r0+a*a)}
report("the potential A_0(K) is constant on the sphere r = r_0", okv)
okr = True; low = 10.0; high = 0.0
for _ in range(400):                          # torus Sigma = s^2 with a Omega = 1 - s^2/a^2; r and cos(theta) rational on the circle
    a = Fr(rng.randint(1, 40), 7); Q = q_(6); M_ = q_(6); s = a/Fr(rng.randint(10**5, 10**6)); u = Fr(rng.randint(-30, 30), 11)
    r = s*(1-u*u)/(1+u*u); ct = s*2*u/(1+u*u)/a; sn2 = 1-ct*ct; Om = (1-s*s/a**2)/a; p = a*a*ct*ct/s**2; Dl = r*r-2*M_*r+a*a+Q*Q
    X1 = 1-a*Om*sn2; X2 = a*((r*r+a*a)*Om-a); qq = (a*a+Q*Q)/a**2
    okr &= X1 == s*s/a**2*(1+p-p*s*s/a**2) and X2 == -p*s*s - r*r*s*s/a**2
    f2 = (Dl*X1**2 - sn2*(X2/a)**2)/s**2; l2 = qq*s*s/a**2; V2 = (Q*r*X1/s**2)**2
    low = min(low, float(f2/l2)); high = max(high, float(V2/l2))
report("torus Sigma = s^2: both identities exact; f_0/l_s >= %.4f and |V_0|/l_s <= %.4f in 400 samples" % (low**.5, high**.5), okr and low > .999 and high <= 4)
okl = True
for l in range(1, 60, 2):
    for n in range(0, 41):
        z = Fr(n, 40); p0, p1 = Fr(1), z; d0, d1 = Fr(0), Fr(1)
        zf = float(z); a0, a1, e0, e1 = 1.0, zf, 0.0, 1.0
        for m in range(1, l): a0, a1, e0, e1 = a1, ((2*m+1)*zf*a1-m*a0)/(m+1), e1, e0+(2*m+1)*a1
        k2 = l*(l+1); W = k2*((1-zf*zf)*e1*e1 + k2*a1*a1)
        okl &= e1*e1 <= W*(1+1e-9)
report("|P_l'| <= W^(1/2) for odd l < 60 at 41 points (floating point)", okl)
print("B. Conservation of the two currents (floating point)")
CUR = []
N = 3                       # variables
def monos(d):
    return [m for m in product(range(d+1), repeat=N) if sum(m) <= d]
class T:                    # truncated Taylor polynomial, degree <= deg
    __slots__ = ('c', 'd')
    def __init__(s, c, d): s.c = c; s.d = d
    @staticmethod
    def const(v, d): return T({(0,0,0): float(v)}, d)
    def _co(s, o): return o if isinstance(o, T) else T.const(o, s.d)
    def __add__(s, o):
        o = s._co(o); d = min(s.d, o.d); r = {}
        for a in (s.c, o.c):
            for m, v in a.items():
                if sum(m) <= d: r[m] = r.get(m, 0.0) + v
        return T(r, d)
    __radd__ = __add__
    def __neg__(s): return T({m: -v for m, v in s.c.items()}, s.d)
    def __sub__(s, o): return s + (-s._co(o))
    def __rsub__(s, o): return s._co(o) - s
    def __mul__(s, o):
        if not isinstance(o, T): return T({m: v*o for m, v in s.c.items()}, s.d)
        d = min(s.d, o.d); r = {}
        for m, v in s.c.items():
            sm = sum(m)
            for n, w in o.c.items():
                if sm + sum(n) <= d:
                    k = (m[0]+n[0], m[1]+n[1], m[2]+n[2]); r[k] = r.get(k, 0.0) + v*w
        return T(r, d)
    __rmul__ = __mul__
    def v(s): return s.c.get((0,0,0), 0.0)
    def compose(s, der):    # sum der[k] (s-s0)^k / k!
        u = T({m: x for m, x in s.c.items() if sum(m)}, s.d); r = T.const(der[0], s.d); p = T.const(1, s.d); f = 1.0
        for k in range(1, s.d+1):
            p = p*u; f *= k; r = r + p*(der[k]/f)
        return r
    def inv(s):
        x = s.v(); return s.compose([(-1)**k*math.factorial(k)/x**(k+1) for k in range(s.d+1)])
    def sqrt(s):
        x = s.v(); der = [math.sqrt(x)]; e = 0.5
        for k in range(1, s.d+1): der.append(der[-1]*(e-k+1)/x)
        return s.compose(der)
    def __truediv__(s, o): return s*o.inv() if isinstance(o, T) else s*(1.0/o)
    def D(s, i):
        r = {}
        for m, v in s.c.items():
            if m[i]:
                n = list(m); n[i] -= 1; r[tuple(n)] = v*m[i]
        return T(r, s.d-1)
R3 = range(3)
def eps(i, j, k): return (i-j)*(j-k)*(k-i)/2
def det(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
                    + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def inv3(M):
    d = det(M); r = [[None]*3 for _ in R3]
    for i in R3:
        for j in R3:
            a, b = [k for k in R3 if k != j], [k for k in R3 if k != i]
            r[i][j] = (M[a[0]][b[0]]*M[a[1]][b[1]] - M[a[0]][b[1]]*M[a[1]][b[0]])*((-1)**(i+j))/d
    return r
def sm(xs):
    r = None
    for x in xs: r = x if r is None else r + x
    return r
def geometry(f, h, om, V, L):
    """Coordinate components (base covariant tensors) of the required trace reversal and source.
    returns R00, R0i (e_0, lifted d_i), Rij (lifted), I0 (=I^0 frame), I^i (base contravariant)."""
    hi = inv3(h); rt = det(h).sqrt()
    dh = [[[h[i][j].D(k) for k in R3] for j in R3] for i in R3]
    G = [[[sm(hi[a][b]*(dh[b][i][j]+dh[b][j][i]-dh[i][j][b]) for b in R3)*0.5 for j in R3] for i in R3] for a in R3]
    Ric = [[sm(G[a][i][j].D(a) - G[a][i][a].D(j) + sm(G[a][a][b]*G[b][i][j] - G[a][j][b]*G[b][i][a] for b in R3) for a in R3)
            for j in R3] for i in R3]
    df = [f.D(i) for i in R3]
    Hf = [[df[i].D(j) - sm(G[a][i][j]*df[a] for a in R3) for j in R3] for i in R3]
    F = [[om[j].D(i) - om[i].D(j) for j in R3] for i in R3]
    Fup = [[sm(hi[i][a]*hi[j][b]*F[a][b] for a in R3 for b in R3) for j in R3] for i in R3]
    B2 = sm(F[i][j]*Fup[i][j] for i in R3 for j in R3)*0.5
    lap = sm(hi[i][j]*Hf[i][j] for i in R3 for j in R3)
    R00 = lap/f + B2*(f*f)*0.5
    Hv = [sm((rt*f*f*f*Fup[i][j]).D(i) for i in R3)/rt for j in R3]
    R0 = [sm(h[j][a]*Hv[a] for a in R3)/(f*f)*0.5 for j in R3]
    FF = [[sm(F[i][a]*F[j][b]*hi[a][b] for a in R3 for b in R3) for j in R3] for i in R3]
    R = [[Ric[i][j] - Hf[i][j]/f + FF[i][j]*(f*f)*0.5 for j in R3] for i in R3]
    # Maxwell: A = V dt + L ; F = dV^(dt+om) + (dL - dV^om)
    dV = [V.D(i) for i in R3]
    E = [dV[i]/f for i in R3]                                    # F(e_i, e_0)
    M = [[L[j].D(i)-L[i].D(j) - dV[i]*om[j] + dV[j]*om[i] for j in R3] for i in R3]
    Mup = [[sm(hi[i][a]*hi[j][b]*M[a][b] for a in R3 for b in R3) for j in R3] for i in R3]
    Eu = [sm(hi[i][a]*E[a] for a in R3) for i in R3]
    E2 = sm(E[i]*Eu[i] for i in R3); M2 = sm(M[i][j]*Mup[i][j] for i in R3 for j in R3)*0.5
    c = 1/(4*math.pi)
    T00 = (E2+M2)*0.5*c
    T0 = [sm(M[i][a]*Eu[a] for a in R3)*(-c) for i in R3]
    MM = [[sm(M[i][a]*M[j][b]*hi[a][b] for a in R3 for b in R3) for j in R3] for i in R3]
    Tij = [[(E[i]*E[j]*(-1.0) + MM[i][j] - h[i][j]*(M2-E2)*0.5)*c for j in R3] for i in R3]
    p8 = 1/(8*math.pi)
    # 4 pi I^nu = nabla_mu F^{nu mu} = (1/sqrt g) d_mu( sqrt g F^{nu mu} ), sqrt g = f sqrt h
    # base components: F^{i j}=M^{ij};  frame 0-component of the vector: use F^{0 i} via (dt+om)
    # F^{(dt+om) , i} = g-raised: vector field W^i = F(eta^#.., ) ; eta^# = -K/f^2 , F(K,e_i) = -dV_i
    sg = f*rt
    Ii = [sm((sg*Mup[i][j]).D(j) for j in R3)/sg for i in R3]
    # coordinate t-component: F^{t i} = F^{eta i} - om_j F^{j i}, F^{eta i} = (1/f^2) dV^i
    Fti = [Eu[i]/f - sm(om[j]*Mup[j][i] for j in R3) for i in R3]
    It = sm((sg*Fti[i]).D(i) for i in R3)/sg
    I0 = (It + sm(om[i]*Ii[i] for i in R3))*f                    # f (dt+om)(I)
    I0b = sm((rt*Eu[i]).D(i) for i in R3)/rt + sm(F[i][j]*Mup[i][j] for i in R3 for j in R3)*f*0.5
    Iib = [sm((rt*f*Mup[i][j]).D(j) for j in R3)/(rt*f) for i in R3]
    CUR.append(max([abs(I0.v()-I0b.v())] + [abs(Ii[i].v()-Iib[i].v()) for i in R3]))
    q = lambda x: x*c
    return (R00*p8 - T00, [R0[i]*p8 - T0[i] for i in R3], [[R[i][j]*p8 - Tij[i][j] for j in R3] for i in R3],
            q(I0), [q(x) for x in Ii], rt, hi)
def solve(A, b):
    n = len(b); M = [r[:]+[x] for r, x in zip(A, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i])); M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i:
                t = M[r][i]/M[i][i]; M[r] = [x-t*y for x, y in zip(M[r], M[i])]
    return [M[i][n]/M[i][i] for i in range(n)]
def forward(S, bp, bm, m, j0, j):
    """S = mixed tensor h^{-1}k in an orthonormal frame, symmetric 3x3 -> H, y's, v's"""
    e1 = sum(S[i][i] for i in R3); S2 = [[sum(S[i][k]*S[k][l] for k in R3) for l in R3] for i in R3]
    e2 = (e1*e1 - sum(S2[i][i] for i in R3))/2
    d = (e2+bp*bp)*bm + (e2+bm*bm)*bp
    yp = (bm + (e2+bm*bm)*j0)/d; ym = (bp - (e2+bp*bp)*j0)/d
    vp = [(-m[i] + bm*j[i])/(bp+bm) for i in R3]; vm = [vp[i]-j[i] for i in R3]
    L = [[(e2 if i == l else 0) + 2*(S[i][l] - (S2[i][l] - e1*S[i][l] + (e2 if i == l else 0))) for l in R3] for i in R3]
    H = [[(yp+ym)*L[i][l] + vp[i]*vp[l]/yp + vm[i]*vm[l]/ym for l in R3] for i in R3]
    return H, yp, ym, vp, vm
IDX = [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
def invert(H, bp, bm, m, j0, j, S):
    for it in range(60):
        H0 = forward(S, bp, bm, m, j0, j)[0]
        r = [H[a][b]-H0[a][b] for a, b in IDX]
        if max(map(abs, r)) < 1e-14: break
        J = []
        for a, b in IDX:
            h = 1e-6; P = [x[:] for x in S]; Q = [x[:] for x in S]
            P[a][b] += h; Q[a][b] -= h
            if a != b: P[b][a] += h; Q[b][a] -= h
            hp, hm = forward(P, bp, bm, m, j0, j)[0], forward(Q, bp, bm, m, j0, j)[0]
            J.append([(hp[x][y]-hm[x][y])/(2*h) for x, y in IDX])
        dS = solve([[J[c][r_] for c in range(6)] for r_ in range(6)], r)
        s = min(1.0, 0.3/max(map(abs, dS)))
        for (a, b), x in zip(IDX, dS):
            S[a][b] += s*x
            if a != b: S[b][a] += s*x
    return S, max(map(abs, r))
def chol(h):
    l = [[0.0]*3 for _ in R3]
    for i in R3:
        for j in range(i+1):
            s = h[i][j] - sum(l[i][k]*l[j][k] for k in range(j))
            l[i][j] = math.sqrt(s) if i == j else s/l[j][j]
    return l
def currents(data, x, sigma, e, S0):
    deg = 3
    X = [T({(0,0,0): x[i], tuple(int(k == i) for k in R3): 1.0}, deg) for i in R3]
    f, h, om, V, L = data(X)
    R00, R0, Rs, I0, Ii, rt, hi = geometry(f, h, om, V, L)
    val = lambda t: t.v()
    hv = [[h[i][j].v() for j in R3] for i in R3]; l = chol(hv)
    li = [[0.0]*3 for _ in R3]                                   # inverse of l
    for c in R3:
        col = solve(l, [float(i == c) for i in R3])
        for i in R3: li[i][c] = col[i]
    # orthonormal frame E_a = li[a][i] d_i ; covector comps multiply by li, contravariant by l^T
    D = R00.v(); fr = lambda M: [[sum(li[a][i]*li[b][j]*M[i][j] for i in R3 for j in R3) for b in R3] for a in R3]
    H = fr([[Rs[i][j].v()/D for j in R3] for i in R3]); m = [sum(li[a][i]*R0[i].v() for i in R3)/D for a in R3]
    j = [sum(l[i][a]*Ii[i].v() for i in R3)/(e*D) for a in R3]; j0 = I0.v()/(e*D)
    fv, Vv = f.v(), V.v(); bp, bm = (sigma+e*Vv)/fv, (sigma-e*Vv)/fv
    S, res = invert(H, bp, bm, m, j0, j, [r[:] for r in S0])
    _, yp, ym, vp, vm = forward(S, bp, bm, m, j0, j)
    sg = fv*rt.v()
    up = lambda v: [sum(li[a][i]*v[a] for a in R3) for i in R3]  # frame vector -> base vector
    ei = lambda S: S
    a_ok = all(sum(t*t for t in v)**.5 < b*y for v, b, y in ((vp, bp, yp), (vm, bm, ym)))
    e1 = sum(S[i][i] for i in R3)
    pos = S[0][0] > 0 and S[0][0]*S[1][1]-S[0][1]**2 > 0 and det(S) > 0
    return ([sg*D*t for t in up(vp)], [sg*D*t for t in up(vm)], dict(D=D, res=res, ok=D > 0 and yp > 0 and ym > 0 and a_ok and pos, S=S, m=max(map(abs, m)), j=max(map(abs, j+[j0]))))
def random_data(seed, amp, charge):
    rnd = random.Random(seed); g = lambda s: rnd.uniform(-s, s)
    co = [[g(.004) for _ in R3] for _ in range(9)]; q = [[[g(.05) for _ in R3] for _ in R3] for _ in range(9)]
    def poly(X, n): return sm([X[i]*co[n][i] for i in R3] + [X[i]*X[j]*q[n][i][j] for i in R3 for j in R3])
    n = [rnd.gauss(0, 1) for _ in R3]; w = [[g(.6) for _ in R3] for _ in R3]
    def data(X):
        s2 = sm(X[i]*X[i] for i in R3)
        psi = s2*10.0
        f = 1 + poly(X, 0) + psi
        h = [[(poly(X, 1+i+j) if i != j else 1 + poly(X, 5+i))*(1-psi)*(1-psi) for j in R3] for i in R3]
        om = [sm(X[j]*w[i][j] for j in R3)*amp + X[(i+1) % 3]*X[(i+2) % 3]*(0.004*amp*n[i]) for i in R3]
        V = (X[0]*0.004 + X[1]*X[2]*0.01 + X[0]*X[0]*0.01)*charge
        L = [X[(i+1) % 3]*(0.004*charge) + X[i]*X[(i+2) % 3]*(0.005*charge*n[i]) for i in R3]
        return f, h, om, V, L
    return data
def test(seed, amp, charge, h=1e-3):
    data = random_data(seed, amp, charge); sigma, e = 0.2, 1/16
    x0 = [0.0012, -0.0008, 0.001]; S0 = [[float(i == j) for j in R3] for i in R3]
    _, _, info = currents(data, x0, sigma, e, S0); S0 = info['S']
    out = []
    for w in (0, 1):
        terms = []
        for i in R3:
            v = []
            for k in (-2, -1, 1, 2):
                x = x0[:]; x[i] += k*h; r = currents(data, x, sigma, e, S0); v.append(r[w][i])
            terms.append((v[0]-8*v[1]+8*v[2]-v[3])/(12*h))
        out.append((sum(terms), max(map(abs, terms))))
    return info, out

for seed, amp, ch in ((1, 0, 0), (2, 1, 0), (3, 3, 0), (4, 6, 0), (5, 1, 1), (6, 3, 1), (7, 6, 1)):
    info, out = test(seed, amp, ch)
    rel = max(abs(d)/t if t > 1e-12 else abs(d) for d, t in out)
    report('metric %d (twist %d, field %d): admissible, |div J|/|largest term| = %.1e' % (seed, amp, ch, rel), info['ok'] and info['res'] < 1e-12 and rel < 1e-6)
report("formula (current) for the Maxwell current against the coordinate divergence, largest difference %.1e" % max(CUR), max(CUR) < 1e-10)
print("-"*78); print(f"{COUNT} checks, {len(FAILS)} failed, {time.time()-T0_:.1f} s"); sys.exit(bool(FAILS))
