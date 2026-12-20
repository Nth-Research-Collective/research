#!/usr/bin/env python3
"""Self-contained Python 3 stdlib verification suite for the SGD last-iterate exponent paper.

Verifies:
  1. Exact rational polynomial identities (stochastic join, leaf, spiral, selection, implicit root, exponents).
  2. Exact rational inequalities for the balanced noise tree parameters.
  3. Exact-expectation stochastic join check on a 2D nonlinear 1-smooth convex objective with martingale noise.
  4. Numerical sweep of the implicit function root and local perturbation bounds (eq. for |e| and J).
  5. Signed spiral invariant + full forward GD simulation on the coupled multi-transfer objective (including negative steps and large b_i).
  6. Selection minimization submodularity, (V_Lambda/c)^v <= a^v n + Lambda^v, and g(t) <= 1.
  7. Signed fresh-coordinate Huber noise lower bound simulation.

Run with: python3 -I -B verify_sgd_exponent.py
"""

from collections import defaultdict
from fractions import Fraction as Q
import math
import random


class Poly(dict):
    """Exact multivariate polynomial over Q."""

    def __init__(self, value):
        if isinstance(value, str):
            value = {(value,): Q(1)}
        elif not isinstance(value, dict):
            value = {(): Q(value)}
        super().__init__((k, Q(v)) for k, v in value.items() if v)

    def __add__(self, other):
        acc = defaultdict(Q, self)
        for k, v in Poly(other).items():
            acc[k] += v
        return Poly(acc)

    __radd__ = __add__

    def __mul__(self, other):
        acc = defaultdict(Q)
        for k, v in self.items():
            for j, w in Poly(other).items():
                acc[tuple(sorted(k + j))] += v * w
        return Poly(acc)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __pow__(self, n):
        if n == 0:
            return Poly(1)
        return self * (self ** (n - 1))


def assert_zero(p, label=""):
    res = Poly(p)
    assert not res, f"Nonzero polynomial ({label}): {res}"


def check_exact_algebra():
    """Verify all exact algebraic identities over Q."""
    L, R, d, t, eA, eB, e, F, u, v, H, Z, pB = map(
        Poly, "L R d t eA eB e F u v H Z pB".split()
    )
    mu = 1 + d
    s = R - 1
    T = L + R + d
    W = R - d
    # Scale b, a, K by W = R - d to stay polynomial
    b = L + d - t * (R - 1)
    a = b + t * W
    K = W + a + b
    DA = eA * L ** 2 - L
    DB = eB * R ** 2 - R
    DT = e * T ** 2 - T

    # Weight conservation: a*s + b*(1 - d) = L + d (after multiplying by W)
    assert_zero(a * s + b * (1 - d) - (L + d) * W, "weight_conservation")

    # Stochastic join identity (scaled by W)
    Rm = 2 * s * F - pB - DB * v ** 2 - s * u ** 2 - H ** 2 - 2 * H * (d * u + Z)
    Rq = -pB - (DB + s) * v ** 2 + H ** 2 + 2 * H * v
    Qmq = 2 * F - u ** 2 - v ** 2 - 2 * v * (H + d * u + Z)
    Qqm = -2 * F + (2 * mu - 1) * u ** 2 - v ** 2 + 2 * u * (H + v)

    lhs = W * (pB + 2 * (L - 1 + mu) * F + (DA + mu * (1 - mu)) * u ** 2 + (DB - DT) * v ** 2)
    rhs = (
        K * pB
        + a * Rm
        + b * Rq
        + b * Qmq
        + b * d * Qqm
        + (W * eA * L ** 2 - K * d ** 2) * u ** 2
        + (K * eB * R ** 2 - W * (e * T ** 2 + t)) * v ** 2
        + W * t * (H + d * u) ** 2
        + 2 * (a * H + b * v) * Z
    )
    assert_zero(lhs - rhs, "stochastic_join_identity")

    # Comparator shift, leaf descent, square completion, and gradient monotonicity
    z, g, x, w = map(Poly, "z g x w".split())
    assert_zero(2 * g * (x - z) - (g - w) ** 2 + w ** 2 - (2 * g * (x - (z - w)) - g ** 2), "comparator_shift")
    h, r = map(Poly, "h r".split())
    assert_zero(2 * h * g * r + (g - r) ** 2 - h * (g * g + r * r) - (1 - h) * (g - r) ** 2, "leaf_descent")
    assert_zero(h * (2 * (h + s) + 1 - h) + s * (1 + s) - (s + h) * (1 + s + h), "leaf_mass_sum")
    assert_zero((t * (H + d * u) + a * Z) ** 2 - (t ** 2 * (H + d * u) ** 2 + 2 * t * a * (H + d * u) * Z + a ** 2 * Z ** 2), "square_completion_H")
    assert_zero((t * v + b * Z) ** 2 - (t ** 2 * v ** 2 + 2 * t * b * v * Z + b ** 2 * Z ** 2), "square_completion_v")
    assert_zero((g - d) ** 2 - g * g + 2 * d * (g + Z) - d * d - 2 * d * Z, "grad_norm_step")

    # Spiral ODE, transfer, selection perturbation, singleton split, Huber terminal value
    k, hh, AA, LL, uu, ww, tt, DD, aa, bb = map(Poly, "k hh AA LL uu ww tt DD aa bb".split())
    assert_zero((1 + k * k) * (-AA + k * k * hh + AA - hh) + (1 + k * k) * hh * (1 - k * k), "spiral_normal_ode")
    assert_zero(k * ((1 + k * k) * hh + LL) - k * (hh + k * k * hh + LL), "spiral_tangent_ode")
    assert_zero(ww - 2 * tt + bb * tt - ww - (bb - 2) * tt, "transfer_excess")
    assert_zero(tt * ((1 + uu) * tt - uu * tt * Q(1, 2)) * Q(1, 2) - tt * tt * Q(1, 4) - (1 + uu) * tt * tt * Q(1, 4), "final_huber_val")
    assert_zero((uu - tt) * (2 * uu * ww + 2 * uu * tt + tt * tt) - 2 * uu * uu * ww - (2 * uu * tt * (uu - ww) - uu * tt * tt - tt ** 3), "selection_perturbation")
    assert_zero((aa + uu) ** 2 - 4 * (aa - 1) * (1 + uu) - (uu - aa + 2) ** 2, "lambda_terminal_ineq")
    assert_zero((1 + DD) ** 2 - 2 * (1 + DD) - (DD ** 2 - 1), "silver_quadratic")

    # Implicit function local derivative identities
    xx, yy, zz = map(Poly, "xx yy zz".split())
    A = 1 + xx + yy
    assert_zero(A ** 2 * (1 - yy) - (1 + 2 * xx + yy) - (xx - yy * A) * (xx + yy), "ideal_root")
    assert_zero((1 + xx) * A - (1 - yy) * (1 + 2 * xx + yy) - (xx * xx + 3 * xx * yy + yy + yy * yy), "D_minus_2_over_A")
    assert_zero((2 * (1 + zz) - 2) * (zz - 1) - (3 - 2 * zz) * (2 * (zz - 1) + 2) * (1 + zz) - 4 * (zz * zz - 2) * zz, "equal_split_deriv")

    # Three-regime exponent junctions
    p, alpha = map(Poly, "p alpha".split())
    assert_zero(p + (2 * p - 2) * Q(1, 2) - (2 * p - 1), "junction_half")
    assert_zero(p + (2 * p - 2) * p - p * (2 * p - 1), "junction_p")
    assert_zero((2 * p - 1) * (alpha + Q(1, 2)) - (p + (2 * p - 2) * alpha) - (alpha - Q(1, 2)), "regime_order_half")
    S, d0 = map(Poly, "S d0".split())
    assert_zero(d0 * ((1 + 2 * S) * d0 - S * d0) - d0 * d0 * Q(1, 2) - (1 + 2 * S) * d0 * d0 * Q(1, 2), "huber_1d_val")

    # Exact rational bounds for tree parameters
    assert Q(141, 100) ** 2 < 2 < Q(142, 100) ** 2
    assert 3 - 2 * Q(141, 100) == Q(9, 50)
    assert 7 + 5 * Q(142, 100) < 16  # rho^3 < 16 => nu > 3/4
    assert Q(8, 7) ** (-3) + Q(8, 7) ** 2 < 2
    assert Q(4, 5) ** 2 + Q(9, 50) * Q(5, 4) ** 3 < 1
    assert Q(5, 4) < Q(8, 7) ** 2
    assert 10 * (1 - Q(3, 4)) < 3
    assert 14 * Q(3, 4) > 10
    assert 23 - 60 < -30 and -30 + 11 < -16 and 23 + 60 == 83 <= 84
    assert max(14, 83 + 1) <= 84

    # Explicit rational bounds for Lemma 3.1 (eps0=delta0=1e-3, C_*=600) and Prop 3.2 (D>=50)
    C_star, D_min, eps0 = Q(600), Q(50), Q(1, 1000)
    assert Q(11, 10) ** 2 > 1 + eps0
    K_z2 = 1 + 2 * (Q(1, 2) + Q(55, 100) - eps0) / Q(45, 100)
    assert Q(1, 2) ** 2 * K_z2 > 1 + eps0
    b_max = (Q(11, 10) + Q(55, 100)) / Q(45, 100)
    a_max = b_max + eps0
    assert a_max ** 2 + b_max ** 2 < 30
    K_max = 1 + eps0 + 2 * b_max
    assert K_max < 9 and 9 * Q(1, 4) ** 2 < 1 - eps0
    assert Q(11, 10) ** 2 * (Q(2) / Q(45, 100)) < 6
    assert 2 * Q(11, 10) * (1 + Q(11, 10)) / (Q(45, 100) ** 2) < 23
    assert Q(2) / Q(45, 100) < 5
    assert 23 + 2 * Q(11, 10) * 9 < 43
    assert 43 * 2 < C_star and 5 + 43 * 12 + 2 < C_star
    # Near x=1 exact rational interval: x in [0.999, 1.001], y in [0.413, 0.416]
    x_lo, x_hi = Q(999, 1000), Q(1001, 1000)
    y_lo, y_hi = Q(413, 1000), Q(416, 1000)
    assert y_lo ** 2 * (1 + 2 * x_lo + y_lo) / ((1 - y_lo) * x_lo ** 2) < Q(999, 1000)
    assert y_hi ** 2 * (1 + 2 * x_hi + y_hi) / ((1 - y_hi) * x_hi ** 2) > Q(1001, 1000)
    J_hi = (1 + 2 * x_hi + y_hi) / ((1 - y_hi) * (1 + x_lo + y_lo) ** 2)
    D_hi = 2 * (1 + x_hi) / ((1 - y_hi) * (1 + 2 * x_lo + y_lo))
    D_lo = 2 * (1 + x_lo) / ((1 - y_lo) * (1 + 2 * x_hi + y_hi))
    assert J_hi * (D_hi - Q(2) / (1 + x_hi + y_hi)) / (Q(999, 1000) * (D_lo + Q(2) / y_hi)) * Q(1001, 1000) < Q(9, 50)
    assert y_lo - 12 * x_hi * eps0 > Q(400, 1000)
    assert (x_hi / (1 + x_lo + Q(400, 1000))) ** 2 < Q(9, 50)
    # Near x=0 exact rational bounds
    assert 2 * (Q(1, 1000) + Q(33, 10000) + Q(11, 10) + Q(121, 100000)) / Q(99, 100) < 3
    assert Q(11, 10) / (Q(999, 1000) * 2) < Q(6, 10)
    assert Q(10031, 10000) / Q(99, 100) < 2
    assert 2 * 3 * Q(6, 10) * (1 + eps0) < 4 < C_star
    # Tree inequalities at D >= 50
    r_min = D_min ** (-10)
    assert r_min < eps0 and 2 * D_min ** (-16) < Q(1, 10000)
    assert (1 - r_min / 2) ** 4 * (1 + r_min) ** 3 > 1
    assert (1 - r_min / 2) * (1 + Q(2, 5) * r_min) < 1
    assert 24 * C_star * D_min ** (-37) <= D_min ** (-30)
    assert 6 * C_star * D_min ** (-19) <= D_min ** (-16)
    assert 10 * C_star * D_min ** (-3) < Q(6, 10)
    assert (1 + 2 * C_star * D_min ** (-30)) * Q(4, 5) ** 2 + Q(9, 50) * Q(5, 4) ** 3 < 1
    assert 24 * (30 + 16) <= 15000
    assert math.exp(49) > 4 * (50 ** 10)
    print("PASS [1/6]: exact rational polynomial identities and explicit Lemma 3.1 / Prop 3.2 constants")


def check_implicit_function_sweep():
    """Numerically verify the implicit root z^2 K = 1 - eA and local estimates."""
    def F_ideal(x):
        return 0.5 * (1.0 + x + math.sqrt((1.0 + x) ** 2 + 4.0 * x))

    def solve_z(x, d, eA, t):
        def fn(z):
            xz = x * z
            K = 1.0 + t + 2.0 * (x + xz - t * (1.0 - d)) / (1.0 - xz)
            return z * z * K - (1.0 - eA)

        lo = 0.0
        hi = min(2.0, 0.99 / x) if x > 0 else 2.0
        assert fn(lo) < 0.0 and fn(hi) > 0.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if fn(mid) < 0.0:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    max_ratio_near1 = 0.0
    max_LT2_near1 = 0.0
    max_ratio_near0 = 0.0
    for x in [0.99, 1.0, 1.01]:
        for d in [0.0, 0.25, 0.5, 1.0]:
            for eA in [-1e-4, -1e-5, 1e-5, 1e-4]:
                z0 = solve_z(x, d, eA, 0.0)
                y0 = x * z0
                assert 0.0 < y0 < 1.0
                K0 = 1.0 + 2.0 * (x + y0) / (1.0 - y0)
                J0 = K0 / ((1.0 + x + y0) ** 2)
                max_ratio_near1 = max(max_ratio_near1, abs(1.0 - J0) / abs(eA))
                max_LT2_near1 = max(max_LT2_near1, (x / (1.0 + x + y0)) ** 2)
                for t in [0.0, 1e-7, 1e-6]:
                    z = solve_z(x, d, eA, t)
                    y = x * z
                    b = (x + y - t * (1.0 - d)) / (1.0 - y)
                    assert b >= 0.0 and y < 1.0

    for x in [1e-4, 1e-3, 1e-2, 5e-2]:
        for d in [0.0, 0.5, 1.0]:
            for eA in [-1e-4, 1e-4]:
                z0 = solve_z(x, d, eA, 0.0)
                y0 = x * z0
                K0 = 1.0 + 2.0 * (x + y0) / (1.0 - y0)
                J0 = K0 / ((1.0 + x + y0) ** 2)
                max_ratio_near0 = max(max_ratio_near0, abs(1.0 - J0) / (abs(eA) * x * x))
                for t in [0.0, min(1e-7, 0.5 * x)]:
                    z = solve_z(x, d, eA, t)
                    y = x * z
                    b = (x + y - t * (1.0 - d)) / (1.0 - y)
                    assert b >= 0.0 and y < 1.0

    assert max_ratio_near1 < 9.0 / 50.0, max_ratio_near1
    assert max_LT2_near1 < 9.0 / 50.0, max_LT2_near1
    assert max_ratio_near0 < 2.0, max_ratio_near0
    print(
        f"PASS [2/6]: implicit root sweep (near-1 |1-J|/|eA|={max_ratio_near1:.4f} < 0.18, "
        f"(L/T)^2={max_LT2_near1:.4f} < 0.18, near-0 |1-J|/(|eA|x^2)={max_ratio_near0:.4f})"
    )


def check_nonlinear_stochastic_join():
    """Exact-expectation verification of the stochastic join identity on a 2D nonlinear 1-smooth convex objective."""
    # f(x0, x1) = 0.15*(x0^2 + x1^2) + 0.4*log(cosh(x0 - 0.5*x1))
    # Hessian norm <= 0.3 + 0.4*(1 + 0.25) = 0.8 <= 1.
    def f(x):
        z = x[0] - 0.5 * x[1]
        # stable log(cosh(z))
        lc = abs(z) + math.log(0.5 * (1.0 + math.exp(-2.0 * abs(z))))
        return 0.15 * (x[0] ** 2 + x[1] ** 2) + 0.4 * lc

    def grad(x):
        th = math.tanh(x[0] - 0.5 * x[1])
        return (0.3 * x[0] + 0.4 * th, 0.3 * x[1] - 0.2 * th)

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    def sub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    def norm2(u):
        return u[0] ** 2 + u[1] ** 2

    def Q_val(xi, gi, fi, xj, gj, fj):
        return 2.0 * (fi - fj) - 2.0 * dot(gj, sub(xi, xj)) - norm2(sub(gi, gj))

    # Block A: 2 steps of size 1 (L = 3, gammaA = 1, wA = 4*3 = 12)
    # Block B: 3 steps of size 1 (R = 4, gammaB = 1, wB = 4*4 = 16)
    hA = [1.0, 1.0]
    hB = [1.0, 1.0, 1.0]
    L = 1.0 + sum(hA)
    R = 1.0 + sum(hB)
    gammaA, gammaB = 1.0, 1.0
    wA, wB = 4.0 * L, 4.0 * R
    t = 0.05
    # Solve K * Delta^2 = gammaA * L^2 by bisection
    def fn_Delta(D):
        b = (L + D - t * (R - 1.0)) / (R - D)
        a = b + t
        K = 1.0 + a + b
        return K * D * D - gammaA * L * L

    lo, hi = 0.0, R - 1e-4
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if fn_Delta(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    Delta = 0.5 * (lo + hi)
    mu = 1.0 + Delta
    T = L + R + Delta
    b = (L + Delta - t * (R - 1.0)) / (R - Delta)
    a = b + t
    K = 1.0 + a + b
    gamma = (K * gammaB * R * R - 2.0 * t) / (T * T)
    w_join = (L / T) ** 2 * wA + (K * R * R / (T * T)) * wB + (a * a + b * b) / t

    h_all = hA + [mu] + hB  # 6 steps -> 2^6 = 64 exact martingale realizations
    sigma = 0.35
    x0 = (0.7, -0.4)

    E_PI = 0.0
    E_RHS = 0.0
    E_PA = 0.0
    E_PB = 0.0

    for mask in range(1 << 6):
        xs = [x0]
        gs = [grad(x0)]
        fs = [f(x0)]
        xis = []
        for idx in range(6):
            # State-dependent angle so noise depends nonlinearly on history, still conditionally mean 0, norm = sigma
            theta = 0.7 * xs[-1][0] - 0.3 * xs[-1][1] + 0.5 * idx
            sgn = 1.0 if ((mask >> idx) & 1) else -1.0
            xi = (sgn * sigma * math.cos(theta), sgn * sigma * math.sin(theta))
            xis.append(xi)
            nxt = (xs[-1][0] - h_all[idx] * (gs[-1][0] + xi[0]), xs[-1][1] - h_all[idx] * (gs[-1][1] + xi[1]))
            xs.append(nxt)
            gs.append(grad(nxt))
            fs.append(f(nxt))

        m_idx = 2  # end of A, connecting step mu is at index 2
        q_idx = 6  # end of B

        def block_P(indices, end_idx, gam, mass):
            tot = 0.0
            for i in indices:
                tot += h_all[i] * (2.0 * (fs[i] - fs[end_idx]) + (1.0 - h_all[i]) * norm2(gs[i]))
            tot -= (gam * mass * mass - mass) * norm2(gs[end_idx])
            return tot

        pA = block_P([0, 1], m_idx, gammaA, L)
        pB = block_P([3, 4, 5], q_idx, gammaB, R)
        pI = block_P([0, 1, 2, 3, 4, 5], q_idx, gamma, T)

        u = gs[m_idx]
        v = gs[q_idx]
        H = (sum(h_all[i] * gs[i][0] for i in [3, 4, 5]), sum(h_all[i] * gs[i][1] for i in [3, 4, 5]))
        Z = (
            mu * xis[m_idx][0] + sum(h_all[i] * xis[i][0] for i in [3, 4, 5]),
            mu * xis[m_idx][1] + sum(h_all[i] * xis[i][1] for i in [3, 4, 5]),
        )
        calQ = (
            sum(
                h_all[i]
                * (
                    a * Q_val(xs[m_idx], u, fs[m_idx], xs[i], gs[i], fs[i])
                    + b * Q_val(xs[q_idx], v, fs[q_idx], xs[i], gs[i], fs[i])
                )
                for i in [3, 4, 5]
            )
            + b * Q_val(xs[m_idx], u, fs[m_idx], xs[q_idx], v, fs[q_idx])
            + b * Delta * Q_val(xs[q_idx], v, fs[q_idx], xs[m_idx], u, fs[m_idx])
        )
        assert calQ >= -1e-12
        rhs_val = (
            pA
            + K * pB
            + calQ
            + (gammaA * L * L - K * Delta * Delta) * norm2(u)
            + (K * gammaB * R * R - gamma * T * T - t) * norm2(v)
            + t * norm2((H[0] + Delta * u[0], H[1] + Delta * u[1]))
            + 2.0 * dot((a * H[0] + b * v[0], a * H[1] + b * v[1]), Z)
        )
        E_PI += pI / 64.0
        E_RHS += rhs_val / 64.0
        E_PA += pA / 64.0
        E_PB += pB / 64.0

    err = abs(E_PI - E_RHS)
    assert err < 1e-12, f"Join expectation mismatch: {err}"
    assert E_PA >= -wA * L * L * sigma * sigma - 1e-12
    assert E_PB >= -wB * R * R * sigma * sigma - 1e-12
    assert E_PI >= -w_join * T * T * sigma * sigma - 1e-12
    print(
        f"PASS [3/6]: 2D nonlinear exact-expectation stochastic join "
        f"(|E[P_I]-E[RHS]|={err:.2e}, E[P_I]={E_PI:.4f} >= {-w_join*T*T*sigma*sigma:.4f})"
    )


def check_signed_spiral_and_forward_gd():
    """Verify the signed spiral invariant D and run forward GD on the coupled multi-transfer objective."""
    k = 0.2
    th0 = math.atan(k)
    th1 = math.pi / 2.0

    def h_fn(th):
        return math.exp(k * (th1 - th))

    def n_fn(th):
        return (math.cos(th), math.sin(th))

    def t_fn(th):
        return (-math.sin(th), math.cos(th))

    def v_fn(th):
        hv = h_fn(th)
        nx, ny = n_fn(th)
        tx, ty = t_fn(th)
        return (hv * (nx - k * tx), hv * (ny - k * ty))

    def lam_fn(th):
        return ((1.0 + k * k) / (1.0 - k * k)) * (math.exp((th1 - th) / k) - h_fn(th))

    def B_fn(th):
        vx, vy = v_fn(th)
        lv = lam_fn(th)
        nx, ny = n_fn(th)
        return (vx + lv * nx, vy + lv * ny)

    def m_fn(th):
        return t_fn(th - th0)

    c = h_fn(th0) * math.sqrt(1.0 + k * k)
    W = B_fn(th0)[1]
    C0 = c + W / k
    a_const = max(2.0, 2.0 * (C0 + W / k) / c)

    # Dense check grid for membership in D
    thetas = [th0 + (th1 - th0) * i / 300.0 for i in range(301)]
    m_grid = [m_fn(th) for th in thetas]
    rhs_grid = [m_fn(th)[0] * B_fn(th)[0] + m_fn(th)[1] * B_fn(th)[1] for th in thetas]

    def in_D(r):
        if r[0] <= 0.0 or r[1] < -1e-12:
            return False
        for (mx, my), rhs in zip(m_grid, rhs_grid):
            if mx * r[0] + my * r[1] > rhs + 1e-7:
                return False
        return True

    def project_K(p):
        """Exact Euclidean projection onto K = conv({0} U v([th0, th1]))."""
        px, py = p
        # Check if p is in K: u >= kw, w >= 0, and inside arc
        if px >= k * py - 1e-12 and py >= -1e-12:
            if px <= 0.0 and py <= 0.0:
                return (0.0, 0.0)
            # Ray angle phi = atan2(py, px) in [0, pi/2 - th0]
            phi = math.atan2(max(0.0, py), max(1e-15, px))
            th = phi + th0
            if th0 - 1e-12 <= th <= th1 + 1e-12:
                th_c = min(th1, max(th0, th))
                vx, vy = v_fn(th_c)
                if px * px + py * py <= vx * vx + vy * vy + 1e-12:
                    return (px, py)
        # Otherwise projection lies on boundary: 0, horizontal seg, upper radial seg, or arc.
        best_d2 = float("inf")
        best_q = (0.0, 0.0)
        # Horizontal segment [(0,0), (c,0)]
        qx = min(c, max(0.0, px))
        d2 = (px - qx) ** 2 + py ** 2
        if d2 < best_d2:
            best_d2, best_q = d2, (qx, 0.0)
        # Upper segment [0, (k, 1)]
        tau = min(1.0, max(0.0, (px * k + py) / (1.0 + k * k)))
        q = (tau * k, tau)
        d2 = (px - q[0]) ** 2 + (py - q[1]) ** 2
        if d2 < best_d2:
            best_d2, best_q = d2, q
        # Arc: coarse search + golden section
        best_th = th0
        for i in range(401):
            th = th0 + (th1 - th0) * i / 400.0
            vx, vy = v_fn(th)
            d2 = (px - vx) ** 2 + (py - vy) ** 2
            if d2 < best_d2:
                best_d2, best_q, best_th = d2, (vx, vy), th
        lo = max(th0, best_th - (th1 - th0) / 200.0)
        hi = min(th1, best_th + (th1 - th0) / 200.0)
        # First-order optimality on arc: <p - v(th), t_th> = 0 (strictly decreasing near minimum)
        def d_arc(th):
            vx, vy = v_fn(th)
            tx, ty = t_fn(th)
            return (px - vx) * tx + (py - vy) * ty

        if d_arc(lo) >= 0.0 >= d_arc(hi):
            for _ in range(70):
                mid = 0.5 * (lo + hi)
                if d_arc(mid) > 0.0:
                    lo = mid
                else:
                    hi = mid
            th_opt = 0.5 * (lo + hi)
        else:
            th_opt = lo if (px - v_fn(lo)[0]) ** 2 + (py - v_fn(lo)[1]) ** 2 < (px - v_fn(hi)[0]) ** 2 + (py - v_fn(hi)[1]) ** 2 else hi
        q = v_fn(th_opt)
        d2 = (px - q[0]) ** 2 + (py - q[1]) ** 2
        if d2 < best_d2:
            best_q = q
        return best_q

    def reverse_step(r, alpha):
        """Maximize <r, v> + ((alpha - 1)/2) ||v||^2 over K."""
        if alpha < 1.0:
            v = project_K((r[0] / (1.0 - alpha), r[1] / (1.0 - alpha)))
        else:
            # Maximizer lies on arc; coarse + bisection on derivative <r + (alpha-1)v(th), t_th> = 0
            def obj(th):
                vx, vy = v_fn(th)
                return r[0] * vx + r[1] * vy + 0.5 * (alpha - 1.0) * (vx * vx + vy * vy)

            def d_obj(th):
                vx, vy = v_fn(th)
                tx, ty = t_fn(th)
                return (r[0] + (alpha - 1.0) * vx) * tx + (r[1] + (alpha - 1.0) * vy) * ty

            best_th = th0
            best_val = obj(th0)
            for i in range(1, 401):
                th = th0 + (th1 - th0) * i / 400.0
                val = obj(th)
                if val > best_val:
                    best_val, best_th = val, th
            lo = max(th0, best_th - (th1 - th0) / 200.0)
            hi = min(th1, best_th + (th1 - th0) / 200.0)
            if d_obj(lo) >= 0.0 >= d_obj(hi):
                for _ in range(70):
                    mid = 0.5 * (lo + hi)
                    if d_obj(mid) > 0.0:
                        lo = mid
                    else:
                        hi = mid
                th_opt = 0.5 * (lo + hi)
            else:
                th_opt = lo if obj(lo) > obj(hi) else hi
            v = v_fn(th_opt)
        r_new = (r[0] + alpha * v[0], r[1] + alpha * v[1])
        # Verify v = Pi_K(r_new)
        proj = project_K(r_new)
        assert math.hypot(proj[0] - v[0], proj[1] - v[1]) < 1e-12, (v, proj)
        assert in_D(r_new), f"Left invariant D at alpha={alpha}: r_new={r_new}"
        return v, r_new

    # 1) Random signed reverse chains
    rng = random.Random(20261220)
    for _ in range(10):
        r = (k, 1.0)
        for _ in range(12):
            alpha = rng.uniform(-4.0, 4.0)
            _, r = reverse_step(r, alpha)

    # 2) Full forward GD simulation on coupled multi-transfer objective for a signed schedule
    # Include negative steps AND a huge selected step b1 = 500000 that pushes x_0 < a_0 = 0!
    h_sched = [1.2, -0.7, 0.9, 500000.0, -1.5, 2.1, -0.4, 1.1, 6.5, -0.8, 1.3]
    # Compute running maximum d-list
    P_sums = [0.0]
    for hi in h_sched:
        P_sums.append(P_sums[-1] + hi)
    M_sums = [0.0]
    for p in P_sums[1:]:
        M_sums.append(max(M_sums[-1], p))
    d_list = [M_sums[i + 1] - M_sums[i] for i in range(len(h_sched))]

    # Selected indices (0-based): indices 3 (h=150, d=150) and 8 (h=6.5, d=6.5)
    sel = [3, 8]
    gaps = [h_sched[:3], h_sched[4:8], h_sched[9:]]
    # Verify gap max prefix sums equal sum of d_j over those gaps
    d_gaps = [d_list[:3], d_list[4:8], d_list[9:]]
    s_gaps = []
    for g_h, g_d in zip(gaps, d_gaps):
        ps = [0.0]
        for val in g_h:
            ps.append(ps[-1] + val)
        s_max = max(ps)
        assert abs(s_max - sum(g_d)) < 1e-9, (s_max, sum(g_d))
        s_gaps.append(s_max)

    # Build transfers for the first l=2 gaps
    transfers = []
    D_list = [1.0]
    a_list = [0.0]
    for idx in range(2):
        g_h = gaps[idx]
        s_i = s_gaps[idx]
        r = (k, 1.0)
        for step in reversed(g_h):
            _, r = reverse_step(r, step / 2.0)
        u0, w0 = r
        assert u0 <= C0 + 0.5 * c * s_i + 1e-7
        assert 0.0 <= w0 <= W + 1e-7
        eta = 1.0 / (c * (a_const + s_i))
        z_vec = (1.0 - 2.0 * eta * u0, 2.0 * eta * w0)
        assert z_vec[0] >= z_vec[1] / k - 1e-10
        transfers.append((eta, z_vec))
        b_i = h_sched[sel[idx]]
        D_next = D_list[-1] * (b_i - 2.0) * eta
        a_next = D_list[-1] * z_vec[1]
        D_list.append(D_next)
        a_list.append(a_next)

    delta_fin = D_list[2] / (1.0 + s_gaps[2])

    def grad_G_i(idx, X):
        eta, z_vec = transfers[idx]
        # nabla G(X) = Pi_{2 eta K'}(X - z) = 2 eta * reflect(Pi_K(reflect((X - z)/(2 eta))))
        dx = (X[0] - z_vec[0]) / (2.0 * eta)
        dy = (X[1] - z_vec[1]) / (2.0 * eta)
        px, py = project_K((dx, -dy))
        return (2.0 * eta * px, -2.0 * eta * py)

    def val_G_i(idx, X):
        eta, z_vec = transfers[idx]
        gx, gy = grad_G_i(idx, X)
        return (X[0] - z_vec[0]) * gx + (X[1] - z_vec[1]) * gy - 0.5 * (gx * gx + gy * gy)

    def huber(t_val, delt):
        at = abs(t_val)
        return 0.5 * at * at if at <= delt else delt * at - 0.5 * delt * delt

    def grad_f(x):
        g = [0.0, 0.0, 0.0]
        for idx in range(2):
            Di = D_list[idx]
            ai = a_list[idx]
            gx, gy = grad_G_i(idx, ((x[idx] - ai) / Di, x[idx + 1] / Di))
            g[idx] += 0.5 * Di * gx
            g[idx + 1] += 0.5 * Di * gy
        ex = max(0.0, x[2] - a_list[2])
        if ex > 0.0:
            g[2] += 0.5 * min(ex, delta_fin)
        return g

    def val_f(x):
        tot = 0.0
        for idx in range(2):
            Di = D_list[idx]
            ai = a_list[idx]
            tot += 0.5 * Di * Di * val_G_i(idx, ((x[idx] - ai) / Di, x[idx + 1] / Di))
        ex = max(0.0, x[2] - a_list[2])
        tot += 0.5 * huber(ex, delta_fin)
        return tot

    # Check minimizer at 0
    assert abs(val_f([0.0, 0.0, 0.0])) < 1e-14
    assert max(abs(v) for v in grad_f([0.0, 0.0, 0.0])) < 1e-14

    # Run forward GD from e_1
    x = [1.0, 0.0, 0.0]
    for step_idx, hi in enumerate(h_sched):
        g = grad_f(x)
        x = [x[j] - hi * g[j] for j in range(3)]
        if step_idx == sel[0]:
            # Verify x_0 actually went below a_0 = 0 due to huge b_1 = 150, yet decoupling held!
            assert x[0] < a_list[0]
            assert abs(x[1] - (a_list[1] + D_list[1])) < 1e-9

    f_final = val_f(x)
    # Exact theoretical lower bound from eq:opttransfer on actual h and on d-list
    lb_h = (1.0 / (4.0 * (1.0 + s_gaps[2]))) * ((h_sched[sel[0]] - 2.0) / (c * (a_const + s_gaps[0]))) ** 2 * ((h_sched[sel[1]] - 2.0) / (c * (a_const + s_gaps[1]))) ** 2
    lb_d = (1.0 / (4.0 * (1.0 + sum(d_gaps[2])))) * ((d_list[sel[0]] - 2.0) / (c * (a_const + sum(d_gaps[0])))) ** 2 * ((d_list[sel[1]] - 2.0) / (c * (a_const + sum(d_gaps[1])))) ** 2
    assert f_final >= lb_h * (1.0 - 1e-9), (f_final, lb_h)
    assert lb_h >= lb_d * (1.0 - 1e-9), (lb_h, lb_d)
    print(
        f"PASS [4/6]: signed spiral invariant + forward GD with negative steps & huge b1 "
        f"(f(x_n)={f_final:.6e} >= lb_h={lb_h:.6e} >= lb_d={lb_d:.6e})"
    )


def check_selection_minimization():
    """Verify selection bound (V_Lambda/c)^v <= a^v n + Lambda^v, submodularity, and g(t) <= 1."""
    rng = random.Random(42)
    c = 1.15
    a = 3.5
    P = math.log2(1.0 + math.sqrt(1.0 + c))
    v = 1.0 / P

    # Check g(t) = t^P + (1-t)^P + c*(t*(1-t))^P <= 1 across c in [1.0, 1.5]
    for ci in [1.0, 1.1, 1.25, 1.4, 1.5]:
        Pi = math.log2(1.0 + math.sqrt(1.0 + ci))
        for j in range(1, 1000):
            tt = j / 1000.0
            val = tt ** Pi + (1.0 - tt) ** Pi + ci * ((tt * (1.0 - tt)) ** Pi)
            assert val <= 1.0 + 1e-12, (ci, tt, val)

    def Q_cost(h, sel_mask, Lam):
        n = len(h)
        prod = 1.0
        s = 0.0
        for i in range(n):
            if (sel_mask >> i) & 1:
                if h[i] <= 2.0:
                    return float("inf")
                prod *= c * (a + s) / (h[i] - 2.0)
                s = 0.0
            else:
                s += h[i]
        return prod * c * (Lam + s)

    max_ratio = 0.0
    n = 6
    for _ in range(250):
        Lam = rng.uniform(a, 50.0)
        h = [rng.uniform(0.0, 12.0) for _ in range(n)]
        # Check submodularity on random admissible pairs
        adm = [m for m in range(1 << n) if Q_cost(h, m, Lam) < float("inf")]
        for _ in range(5):
            I = rng.choice(adm)
            J = rng.choice(adm)
            lhs = Q_cost(h, I, Lam) * Q_cost(h, J, Lam)
            rhs = Q_cost(h, I & J, Lam) * Q_cost(h, I | J, Lam)
            assert lhs >= rhs * (1.0 - 1e-12), (lhs, rhs)
        V = min(Q_cost(h, m, Lam) for m in adm)
        ratio = ((V / c) ** v) / (a ** v * n + Lam ** v)
        assert ratio <= 1.0 + 1e-12, ratio
        max_ratio = max(max_ratio, ratio)

    print(f"PASS [5/6]: selection submodularity, g(t)<=1, and (V_Lambda/c)^v bound (max ratio={max_ratio:.4f})")


def check_signed_huber_noise():
    """Verify 1D and fresh-coordinate Huber lower bounds for signed schedules."""
    schedules = [
        [0.0, -1.0, -0.5, 0.2],       # M_n = 0
        [0.4, -0.8, 0.7, -0.2, 0.3],  # M_n = 0.4
        [1.5, -2.0, 3.0, -0.5, 2.2],  # M_n = 4.2
    ]
    sigma = 0.3
    for h in schedules:
        P_s = [0.0]
        for hi in h:
            P_s.append(P_s[-1] + hi)
        M_s = [0.0]
        for p in P_s[1:]:
            M_s.append(max(M_s[-1], p))
        d = [M_s[i + 1] - M_s[i] for i in range(len(h))]
        Mn = M_s[-1]

        # Test 1: 1D noiseless Huber of width delta0 = 1/(1 + 2*Mn)
        d0 = 1.0 / (1.0 + 2.0 * Mn)
        x = 1.0
        for hi in h:
            assert x >= d0 - 1e-12
            g = d0 if x >= d0 else x
            x = x - hi * g
        val1 = d0 * abs(x) - 0.5 * d0 * d0 if abs(x) >= d0 else 0.5 * x * x
        assert val1 >= 1.0 / (2.0 + 4.0 * Mn) - 1e-12

        # Test 2: Fresh-coordinate signed Huber at indices with d_j > 0
        tot = 0.0
        for j, dj in enumerate(d):
            if dj <= 0.0:
                continue
            hj = h[j]
            assert hj >= dj - 1e-12
            delt = hj * sigma / (1.0 + 2.0 * Mn)
            # By symmetry of +/- sigma, simulate +hj*sigma after step j
            xj = hj * sigma
            for k_idx in range(j + 1, len(h)):
                assert xj >= delt - 1e-12
                gk = delt if xj >= delt else xj
                xj = xj - h[k_idx] * gk
            vj = delt * abs(xj) - 0.5 * delt * delt if abs(xj) >= delt else 0.5 * xj * xj
            assert vj >= (dj * dj * sigma * sigma) / (2.0 + 4.0 * Mn) - 1e-12
            tot += vj
        V_d = sum(dj * dj for dj in d)
        assert tot >= (sigma * sigma * V_d) / (2.0 + 4.0 * Mn) - 1e-12

    print("PASS [6/6]: signed 1D and fresh-coordinate Huber lower bounds")


if __name__ == "__main__":
    check_exact_algebra()
    check_implicit_function_sweep()
    check_nonlinear_stochastic_join()
    check_signed_spiral_and_forward_gd()
    check_selection_minimization()
    check_signed_huber_noise()
    print("ALL 6 VERIFICATION CHECKS PASSED.")
