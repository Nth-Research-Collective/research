"""Floating-point illustration only (not a proof).
Growing axisymmetric mode exp(eps t) psi(rho,z) of the massless wave equation on
 -(dt + lam*[ (x dy - y dx)/s^(3/2) + dz/s^2 ])^2 + dx^2+dy^2+dz^2,  s = 1+r^2.
The mode equation is  L_eps psi = -(grad - eps w).(grad - eps w) psi + eps^2 psi = 0.
Finite volumes on a stretched (rho,z) grid, psi=0 on the outer boundary rho or |z| = Rmax.
mu(eps) is the lowest eigenvalue of L_eps; a zero of mu with a positive vector is a growing mode."""
import sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.optimize import brentq

def grid(n, Rmax, a=0.6):
    b = np.arcsinh(Rmax/a)
    r = a*np.sinh(np.linspace(0, b, n+1)); z = a*np.sinh(np.linspace(-b, b, 2*n+1))
    return r, z

def pieces(lam, n, Rmax):
    r, z = grid(n, Rmax)
    rc, zc = (r[1:]+r[:-1])/2, (z[1:]+z[:-1])/2
    nr, nz = len(rc), len(zc)
    A = np.pi*(r[1:]**2-r[:-1]**2); dz = np.diff(z)
    I = lambda i, j: i*nz+j
    rowsK, colsK, vK, rowsC, colsC, vC, rowsD, vD = [], [], [], [], [], [], [], []
    vol = np.outer(A, dz).ravel()
    Rg, Zg = np.meshgrid(rc, zc, indexing='ij')
    s = 1+Rg**2+Zg**2
    wp2 = (lam**2*Rg**2/s**3).ravel()
    def k(a, b, v): rowsK.append(a); colsK.append(b); vK.append(v)
    def c(a, b, v): rowsC.append(a); colsC.append(b); vC.append(v)
    wz2 = np.zeros(nr*nz)
    for i in range(nr):
        for j in range(nz):
            a = I(i, j)
            if i+1 < nr:
                g = 2*np.pi*r[i+1]*dz[j]/(rc[i+1]-rc[i]); b = I(i+1, j)
                k(a, a, g); k(b, b, g); k(a, b, -g); k(b, a, -g)
            else: k(a, a, 2*np.pi*r[-1]*dz[j]/(r[-1]-rc[i]))
            if j+1 < nz:
                h = zc[j+1]-zc[j]; b = I(i, j+1); W = lam/(1+rc[i]**2+z[j+1]**2)**2
                # bilinear form of a face: (dpsi/h - eps W pbar)(dv/h + eps W vbar) * A h
                q = A[i]*h
                k(a, a, q/h**2); k(b, b, q/h**2); k(a, b, -q/h**2); k(b, a, -q/h**2)
                # test v index row, psi column; dv = +-1, vbar = 1/2
                for (row, dv) in ((a, -1.), (b, 1.)):
                    for (col, dp) in ((a, -1.), (b, 1.)):
                        c(row, col, q*W/h*(0.5*dp-0.5*dv))
                        rowsD.append((row, col)); vD.append(-q*W**2*0.25)
            else: k(a, a, A[i]/(z[-1]-zc[j]))
            if j == 0: k(a, a, A[i]/(zc[0]-z[0]))
    N = nr*nz; M = lambda R, C, V: sp.csc_matrix((V, (R, C)), shape=(N, N))
    K = M(rowsK, colsK, vK); C = M(rowsC, colsC, vC)
    rd = np.array(rowsD); D = M(rd[:, 0], rd[:, 1], vD)+sp.diags(vol*(1-wp2))
    return K, C, D.tocsc(), sp.diags(vol).tocsc()

def mu(eps, P, lam):
    """Lowest eigenvalue, and min(psi)/max(psi) of its vector.  The shift lies below the spectrum,
    since the form of L_eps is at least eps^2 (1-|w|^2) >= -eps^2 lam^2 pointwise (up to grid error)."""
    K, C, D, V = P
    w, v = sla.eigs((K+eps*C+eps**2*D).tocsc(), k=1, M=V, sigma=-1.3*eps**2*lam**2, which='LM')
    x = np.real(v[:, 0]); x = x/x[np.argmax(abs(x))]
    return w[0].real, x.min()

CASES = {'a': (80, 40, 200.), 'b': (80, 60, 400.), 'c': (0.9, 40, 200.), 'd': (0.9, 60, 400.)}
if __name__ == '__main__':
    for key in (sys.argv[1:] or CASES):
        lam, n, Rmax = CASES[key]; P = pieces(lam, n, Rmax)
        es = (.03, .05) if lam > 1 else (.01, .1, 1., 10., 40.)
        vals = [mu(e, P, lam) for e in es]
        print('lam', lam, 'n', n, 'Rmax', Rmax, [f'{e}:{m[0]:.3g}' for e, m in zip(es, vals)], flush=True)
        for (a, fa), (b, fb) in zip(zip(es, vals), zip(es[1:], vals[1:])):
            if fa[0] > 0 > fb[0]:
                e = brentq(lambda e: mu(e, P, lam)[0], a, b, xtol=1e-4)
                print('  zero of the lowest eigenvalue: eps = %.4f, 1/eps = %.2f, (value, min psi) = %s' % (e, 1/e, mu(e, P, lam)), flush=True); break
        else: print('  no sign change')
