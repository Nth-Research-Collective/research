"""Do the response equation, its boundary values and the constants C_I, v_1, c_+ fit together on Kerr?

Over W = rho (no pressure) the scaling identity says that the term m_2 sin(theta)/r of the response
function Xi vanishes.  Green's identity with the harmonic function rho on {eps < R < X}, where R is
the distance to the pole p_+, turns this into
   defect = int_{eps<|z-1|<X} Xi dz + 4 c_+ - 4X - 16 v_1 - int rho Lap(Xi)  ->  0,
where Xi = 4u on the axis and Xi = C_I on the rod, and Lap(Xi) is the explicit right side.
The certificate is explicit:  V = V_1 + c_+ V_2,  V_1 = -Phi + (Om/Om') dPhi/dm,  V_2 = the change
of the Kerr hole when the pole p_+ moves up and Omega_H is kept.  nu > 0 gives a point source at p_+.
The defect is of order 1/X.  The test extrapolates it to X = infinity and asks for less than 0.3 percent
of the rotation term 4 Om/mu.  So it is a numerical test and not a proof.
Controls, computed again from the start and put through the same test, which must reject them:
wrong coefficients in Lap(Xi) (2 for 3, then 3 for 4), C_I and v_1 changed by 3 percent, and no
point source 4 c_+.
Run: python3 kerr_response.py   (sympy and numpy, about five seconds)
Not covered: pressure, positivity of Xi between the boundary and infinity.
"""
import numpy as np
import sympy as sp

x, y, m, cp = sp.symbols("x y m c_p", positive=True)
a = sp.sqrt(m**2 - 1)
r = x + m
Sig, A = r**2 + a**2*y**2, (r**2 + a**2)**2 - a**2*(x**2 - 1)*(1 - y**2)
f, om = (x**2 - 1)*Sig/A, 2*m*a*r/A                 # lapse squared, frame dragging; sigma = 1
Om, kap = sp.sqrt((m - 1)/(m + 1))/(2*m), 1/(2*m*(m + 1))
dOm, dkap = sp.diff(Om, m), sp.diff(kap, m)
lam, D = Om/dOm, x**2 - y**2
dz = lambda e: ((x**2 - 1)*y*sp.diff(e, x) + (1 - y**2)*x*sp.diff(e, y))/D
scale = lambda e: (x*(x**2 - 1)*sp.diff(e, x) + y*(1 - y**2)*sp.diff(e, y))/D   # rho d_rho + z d_z
lf = sp.log(f)
gamma = 1 - lam*sp.diff(lf, m) - cp*(lam*sp.diff(lf, m) - scale(lf) - dz(lf))/2
eta2 = -om + lam*sp.diff(om, m) + cp*(lam*sp.diff(om, m) - scale(om) - om - dz(om))/2
fields = {k + t: sp.lambdify((x, y, m, cp), d, "numpy", cse=True)
          for k, e in dict(f=f, om=om, g=gamma, e2=eta2).items()
          for t, d in (("", e), ("x", sp.diff(e, x)), ("y", sp.diff(e, y)))}

def rhs(X, Y, M, c, k1, k3):
    """(x^2 - y^2) Lap(Xi) at prolate coordinates X, Y."""
    v = {k: F(X, Y, M, c) + 0*X for k, F in fields.items()}
    W = np.sqrt((X**2 - 1)*(1 - Y**2))
    dW = (X*W/(X**2 - 1), -Y*W/(1 - Y**2))
    f, g, e2 = v["f"], v["g"], v["e2"]
    df, do, dg, de = [(v[k + "x"], v[k + "y"]) for k in ("f", "om", "g", "e2")]
    T = -e2*W/(f*g)                                 # tanh tau = W eta_2/(f eta_1)
    ch = 1/np.sqrt(1 - T**2); sh = T*ch; u = g/(2*ch)
    S = 2*f/W
    out = []
    for i in (0, 1):
        dlS = df[i]/f - dW[i]/W
        dT = -(de[i]*W + e2*dW[i] - e2*W*(df[i]/f + dg[i]/g))/(f*g)
        dt = dT*ch**2
        w = do[i]/S
        al, be = -ch*dlS/2 + sh*w, sh*dlS/2 - ch*w
        out.append((al + dW[i]/(2*W), be, dt + 2*(sh*al + ch*be), dg[i]/g - T*dt))
    dot = lambda p, q: (X**2 - 1)*p[0]*q[0] + (1 - Y**2)*p[1]*q[1]
    a1, be, vpi, th = [tuple(o[j] for o in out) for j in range(4)]
    nb = (vpi[0] - be[0], vpi[1] - be[1])
    return -k1*u*dot(a1, th) - 2*u*(dot(nb, nb) + k3*dot(be, be))

gl = lambda n, lo, hi: (lambda t, w: (lo + (hi - lo)*(t + 1)/2, w*(hi - lo)/2))(*np.polynomial.legendre.leggauss(n))

def defect(M, nu, X, k1=4, k3=3, source=1, ci=1, cv=1, eps=1e-4):
    Omv, kv = float(Om.subs(m, M)), float(kap.subs(m, M))
    mu = float((dOm + nu*dkap).subs(m, M))          # M is the maximiser for this mu
    assert mu > 0
    c = 2*nu*kv/mu
    bulk = axis = 0
    for lo, hi in ((eps, 2), (2, X)):
        s, ws = gl(120, np.log(lo), np.log(hi)); R, wR = np.exp(s), ws*np.exp(s)
        t, wt = gl(60, -1, 1)
        RR, TT = np.meshgrid(R, t, indexing="ij")
        half = np.minimum(RR, 2)                    # x + y = max(R, 2) + min(R, 2) t,  x - y = R
        P = np.maximum(RR, 2) + half*TT
        # rho Lap(Xi) drho dz = (x^2 - y^2) Lap(Xi) dx dy,  dx dy = d(x - y) d(x + y)/2
        bulk += wR @ (rhs((P + RR)/2, (P - RR)/2, M, c, k1, k3)*half/2) @ wt
        axis += wR @ (2*fields["g"](1 + R, 1 - 0*R, M, c))                       # upper axis, z = 1 + R
    s, ws = gl(120, np.log(1), np.log(X - 1)); z, wz = np.exp(s), ws*np.exp(s)   # lower axis, z < -1
    axis += wz @ (2*fields["g"](z, -1 + 0*z, M, c))
    C_I, v1 = ci*2/mu*(Omv + mu*M + nu*kv), cv*(Omv + nu*kv)/mu
    return axis + C_I*(2 - eps) + 4*source*c - 4*X - 16*v1 - bulk, 4*Omv/mu

def relative_limit(M, nu, **wrong):
    (d1, scale), (d2, _) = (defect(M, nu, X, **wrong) for X in (400., 800.))
    return (2*d2 - d1)/scale

if __name__ == "__main__":
    for M, nu in ((1.05, 0), (1.2, 0), (1.4, 0), (1.55, 0), (1.05, 1), (1.2, .5), (1.4, .1)):
        good = relative_limit(M, nu)
        bad = [relative_limit(M, nu, k3=2), relative_limit(M, nu, k1=3),
               relative_limit(M, nu, ci=1.03), relative_limit(M, nu, cv=1.03)]
        if nu:
            bad.append(relative_limit(M, nu, source=0))
        print(f"m = {M}, nu = {nu}: limit of the defect {good:.1e}   controls", *(f"{b:.2f}" for b in bad))
        assert abs(good) < 3e-3
        assert all(abs(b) > 3e-3 for b in bad)
