"""Lemma (spreading of light beams): under the null energy condition and without conjugate points,
   |A(s2) A(s1)^-1| <= exp(sqrt 2) (s2/s1)^c,   c = (1+sqrt 2)/2.
Test 1: random admissible beams (shear with rotating axes, random null energy >= 0).
Test 2: random periodic tidal matrices R = Q(log s)/s^2 with tr Q >= 0, scaled to the edge of having
        conjugate points; the largest growth exponent must stay <= c.
Test 3: the constant c is attained by Q = diag(-1/4, +1/4) (a vacuum wave).
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
rng = np.random.default_rng(6)
c = (1 + np.sqrt(2)) / 2

def test1(n_beams=400, n=2400, span=12.0):
    dt = span / n
    worst = -np.inf
    # beta_t = beta - beta^2 - tau^2 - ric/2 with tau >= 0, ric >= 0 random; keep beta in [0,1]
    beta = rng.uniform(0, 1, n_beams)
    M = np.tile(np.eye(2), (n_beams, 1, 1))
    beta0 = beta.copy()
    phase = rng.uniform(0, np.pi, n_beams)
    level = rng.uniform(0, 1.0, n_beams); ric = rng.uniform(0, .1, n_beams) * (rng.random(n_beams) < .5)
    omega = rng.normal(0, 1.0, n_beams) * (rng.random(n_beams) < .5)
    greedy = rng.random(n_beams) < .3
    for k in range(n):
        if k % 100 == 0:
            level = np.clip(level + rng.normal(0, .3, n_beams), 0, 1.2)
        room = np.maximum(beta - beta**2, 0)
        tau = np.where(greedy, np.sqrt(room), level * np.sqrt(np.maximum(beta, 0)))
        tau = np.where(beta < 0.02, 0.0, tau)
        r = np.where(beta < 0.02, 0.0, ric)
        cs, sn = np.cos(2 * phase), np.sin(2 * phase)
        B = np.empty((n_beams, 2, 2))
        B[:, 0, 0] = beta + tau * cs; B[:, 1, 1] = beta - tau * cs
        B[:, 0, 1] = B[:, 1, 0] = tau * sn
        # exponential of a symmetric 2x2 step
        w, U = np.linalg.eigh(B * dt)
        M = np.einsum('nij,nj,nkj,nkl->nil', U, np.exp(w), U, M)
        beta = beta + dt * (beta - beta**2 - tau**2 - r / 2)
        assert beta.min() > -1e-9 and beta.max() < 1 + 1e-9
        phase = phase + omega * dt
        if k % 20 == 19:
            nrm = np.linalg.norm(M, 2, axis=(1, 2))
            worst = max(worst, (np.log(nrm) - np.sqrt(2) - c * (k + 1) * dt).max())
    return worst

def growth(Q, h, n=400):
    """Largest Floquet exponent (per unit log s) of x_ss = -(Q(log s)/s^2) x; and disconjugacy test."""
    th = (np.arange(n) + .5) * h / n; dth = h / n
    P = np.eye(4)
    for t in th:                      # y = x/sqrt(s): y'' = (1/4 - Q) y
        K = .25 * np.eye(2) - Q(t)
        w, U = np.linalg.eigh(K)
        r = np.sqrt(np.abs(w)); z = r * dth
        ch = np.where(w >= 0, np.cosh(z), np.cos(z))
        sh = np.where(w >= 0, np.sinh(z), np.sin(z)) / np.where(r > 0, r, 1)
        sh = np.where(r > 1e-12, sh, dth); dsh = np.where(w >= 0, 1, -1) * r * np.where(w >= 0, np.sinh(z), np.sin(z))
        S = np.block([[U @ np.diag(ch) @ U.T, U @ np.diag(sh) @ U.T],
                      [U @ np.diag(dsh) @ U.T, U @ np.diag(ch) @ U.T]])
        P = S @ P
    mu = np.linalg.eigvals(P)
    return .5 + np.log(np.abs(mu)).max() / h, P

def conjugate_free(Q, h, turns=600, n=48):
    """No conjugate points on [0, turns*h] (in log s): det Y never vanishes for Y(0)=0, Y'(0)=1.
    Y at every grid angle of every turn is Phi(theta) P^j (0,1)^T; a QR step with positive diagonal
    keeps the columns independent and does not change the sign of det Y.
    (A first version followed only 12 turns and let beams with slowly rotating multipliers pass.)"""
    th = (np.arange(n) + .5) * h / n; dth = h / n
    Phi = np.empty((n, 4, 4)); P = np.eye(4)
    for i, t in enumerate(th):
        K = .25 * np.eye(2) - Q(t)
        w, U = np.linalg.eigh(K); r = np.sqrt(np.abs(w)) + 1e-300; z = r * dth; pos = w >= 0
        ch = np.where(pos, np.cosh(z), np.cos(z)); sn = np.where(pos, np.sinh(z), np.sin(z))
        S = np.block([[(U * ch) @ U.T, (U * (sn / r)) @ U.T], [(U * (np.where(pos, 1, -1) * r * sn)) @ U.T, (U * ch) @ U.T]])
        P = S @ P; Phi[i] = P
    V = np.vstack([np.zeros((2, 2)), np.eye(2)])
    for j in range(turns):
        Y = Phi[:, :2, :] @ V
        d = Y[:, 0, 0] * Y[:, 1, 1] - Y[:, 0, 1] * Y[:, 1, 0]
        if (d <= 0).any(): return False
        q, r = np.linalg.qr(P @ V); sg = np.sign(np.diag(r)); V = q * sg      # det of the removed factor > 0
    return True

def test2(n_samples=60):
    best = 0
    for _ in range(n_samples):
        h = rng.uniform(.3, 4)
        co = rng.normal(0, 1, (3, 2, 2)); off = rng.normal(0, 1, 2); tr = rng.uniform(0, .6) * (rng.random() < .5)
        def shape(t, co=co, off=off, tr=tr, h=h):
            a = off[0] + sum(co[m, 0, 0] * np.cos(2*np.pi*(m+1)*t/h) + co[m, 0, 1] * np.sin(2*np.pi*(m+1)*t/h) for m in range(3)) / 3
            b = off[1] + sum(co[m, 1, 0] * np.cos(2*np.pi*(m+1)*t/h) + co[m, 1, 1] * np.sin(2*np.pi*(m+1)*t/h) for m in range(3)) / 3
            return np.array([[a + tr, b], [b, -a + tr]])       # trace 2 tr >= 0
        lo, hi = 0., 3.
        for _ in range(9):
            mid = .5 * (lo + hi)
            if conjugate_free(lambda t: mid * shape(t), h): lo = mid
            else: hi = mid
        g, _ = growth(lambda t: lo * shape(t), h, n=200)
        best = max(best, g)
    return best

if __name__ == "__main__":
    w = test1()
    print(f"test 1: max over 400 random beams of log|A2 A1^-1| - sqrt2 - c log(s2/s1) = {w:.4f}  (must be <= 0)")
    g, _ = growth(lambda t: np.diag([-.25, .25]), 1.0)
    print(f"test 3: vacuum wave Q = diag(-1/4,1/4): exponent {g:.6f},  c = {c:.6f}")
    b = test2()
    print(f"test 2: largest exponent over 60 random periodic beams at the edge of conjugacy = {b:.4f} <= c = {c:.4f}: {b <= c + 1e-3}")
    assert w <= 0 and b <= c + 1e-3 and abs(g - c) < 1e-4
