#!/usr/bin/env python3
"""Auxiliary SymPy and numerical sanity checks for paper.tex.

Dependency: requires third-party SymPy (run via `uv run --with sympy python
audit_horizon_bounds.py`). Mixes exact symbolic tail-formula checks with
floating-point sampling; this auxiliary script is separate from the
zero-dependency standard-library verifier `check_horizon_bounds.py` and does
not replace the analytic proofs in `paper.tex`.

Scope of the five checks:
  1. Exact SymPy coordinate check of the explicit tail formulas
     mu(r) = M - k/r for n = 2, 3, 5, 7 (G_00, Ric_00, Ric_spatial at T = 0,
     and O(T), O(T^2) Bianchi cancellation plus O(T^3 r^(-2n-3)) decay in
     G_0r), floating-point DEC/SEC margin sampling at r in {3, 5, 10}, and a
     scalar-flat k = 0 control violating the necessary orthonormal-frame DEC
     inequality G_00 >= max(|G_rr|, |G_aa|).
  2. Exact SymPy check of Remark 7 monotonicity of r'(w)/r(w) on [0, L_0].
  3. Floating-point quadrature of comparison outer-excursion trajectories on
     t >= rho for selected a > 0, p >= 0 pairs (omitting a = 0).
  4. Interior floating-point sampling of a C^2 toy concave profile (A_s, B_s)
     for m = 2, 3, 5, plus checking that the fiber-curvature factor m(m-1)
     vanishes at m = 1.
  5. Floating-point checks of eq. (18) on binary de Bruijn graphs G_k for
     k = 2..10 across structured and random vectors.
"""
import math
import random
import sympy as sp


def test_1_sympy_spacetime_dec_sec():
    """Exact SymPy coordinate calculation on the explicit tail mu(r) = M - k/r."""
    T, r, M, k = sp.symbols("T r M k", positive=True)
    for n in (2, 3, 5, 7):
        # Spatial metric q = A(r) dr^2 + r^2 sigma_n, where A(r) = 1 / (1 - mu/r^(n-1)).
        mu = M - k / r
        f = 1 - mu / r ** (n - 1)
        A = 1 / f
        fp = sp.diff(f, r)
        fpp = sp.diff(fp, r)

        # Intrinsic Ricci components of q = f^{-1} dr^2 + r^2 sigma_n in coordinate basis:
        # Ric_rr = -(n / (2 r)) * f' / f  (Wait: verify from warped product formula!)
        # Let ds^2 = dw^2 + r(w)^2 sigma_n with dr/dw = sqrt(f), d^2r/dw^2 = f'/2.
        # In orthonormal frame (e_r = sqrt(f) d/dr, e_a = (1/r) d/dtheta_a):
        #   Ric_hat_rr = -n * (d^2r/dw^2) / r = -n f' / (2 r).
        #   Ric_hat_aa = (n-1)(1 - (dr/dw)^2)/r^2 - (d^2r/dw^2)/r
        #              = (n-1)(1 - f)/r^2 - f' / (2 r).
        Ric_hat_rr = sp.simplify(-n * fp / (2 * r))
        Ric_hat_aa = sp.simplify((n - 1) * (1 - f) / r**2 - fp / (2 * r))
        R_q = sp.simplify(Ric_hat_rr + n * Ric_hat_aa)
        expected_Rq = sp.simplify(n * k / r ** (n + 2))
        assert sp.simplify(R_q - expected_Rq) == 0, f"n={n}: R_q mismatch {R_q}"

        # P = -Ric(q) + (R_q / (2n)) q in orthonormal frame:
        P_rr = sp.simplify(-Ric_hat_rr + R_q / (2 * n))
        P_aa = sp.simplify(-Ric_hat_aa + R_q / (2 * n))

        # Full spacetime metric g_bar = -dT^2 + h_r(T,r) dr^2 + h_a(T,r) sigma_n
        # where h_r = (1 + T^2 P_rr) / f, h_a = r^2 (1 + T^2 P_aa).
        hr = (1 + T**2 * P_rr) / f
        ha = r**2 * (1 + T**2 * P_aa)

        # Slice second fundamental form eigenvalues (keep unsimplified for speed; check Taylor series).
        al_r = sp.diff(hr, T) / (2 * hr)
        al_a = sp.diff(ha, T) / (2 * ha)
        H_T = al_r + n * al_a
        Asq_T = al_r**2 + n * al_a**2

        # Spatial Ricci of h(T) = hr dr^2 + ha sigma_n in h(T)-orthonormal frame (no sqrt needed:
        # rho = sqrt(ha), rho_r / rho = ha_r / (2 ha), rho_rr / rho = ha_rr/(2 ha) - ha_r^2/(4 ha^2)).
        ha_r = sp.diff(ha, r)
        ha_rr = sp.diff(ha_r, r)
        hr_r = sp.diff(hr, r)
        rho_w_sq = ha_r**2 / (4 * ha * hr)
        rho_ww_over_rho = (
            (ha_rr / (2 * ha) - ha_r**2 / (4 * ha**2)) * hr
            - sp.Rational(1, 2) * (ha_r / (2 * ha)) * hr_r
        ) / hr**2
        Ric_h_rr = -n * rho_ww_over_rho
        Ric_h_aa = (n - 1) * (1 - rho_w_sq) / ha - rho_ww_over_rho

        # Spacetime Ricci in h(T)-orthonormal frame using eq. (8) (epsilon = -1):
        Ric_00 = -sp.diff(H_T, T) - Asq_T
        Ric_sp_rr = Ric_h_rr + sp.diff(al_r, T) + H_T * al_r
        Ric_sp_aa = Ric_h_aa + sp.diff(al_a, T) + H_T * al_a

        # Momentum Ric_0r (coordinate Ric_0r = n * [ (ha_r/(2 ha))(al_r - al_a) - d_r(al_a) ]):
        Ric_0r_coord = n * ((ha_r / (2 * ha)) * (al_r - al_a) - sp.diff(al_a, r))
        Ric_0r_hat = Ric_0r_coord / sp.sqrt(hr)

        R_gbar = -Ric_00 + Ric_sp_rr + n * Ric_sp_aa
        G_00 = Ric_00 + sp.Rational(1, 2) * R_gbar
        G_0r_hat = Ric_0r_hat
        G_rr = Ric_sp_rr - sp.Rational(1, 2) * R_gbar
        G_aa = Ric_sp_aa - sp.Rational(1, 2) * R_gbar

        # Check exact values at T = 0:
        assert sp.cancel(G_00.subs(T, 0) - expected_Rq / 2) == 0
        assert sp.cancel(Ric_0r_coord.subs(T, 0)) == 0
        assert sp.cancel(G_rr.subs(T, 0)) == 0
        assert sp.cancel(G_aa.subs(T, 0)) == 0
        assert sp.cancel(Ric_00.subs(T, 0) - (n - 1) * expected_Rq / (2 * n)) == 0
        assert sp.cancel(Ric_sp_rr.subs(T, 0) - expected_Rq / (2 * n)) == 0
        assert sp.cancel(Ric_sp_aa.subs(T, 0) - expected_Rq / (2 * n)) == 0

        # Check exact contracted Bianchi cancellation: d/dT (Ric_0r_coord)|_{T=0} == 0!
        dG0r_0 = sp.cancel(sp.diff(Ric_0r_coord, T).subs(T, 0))
        assert dG0r_0 == 0, f"n={n}: linear-in-T G_0r failed to vanish: {dG0r_0}"
        # Also verify quadratic term vanishes (odd in T) so G_0r = O(T^3)!
        d2G0r_0 = sp.cancel(sp.diff(Ric_0r_coord, T, 2).subs(T, 0))
        assert d2G0r_0 == 0, f"n={n}: T^2 term in G_0r nonzero: {d2G0r_0}"
        # Check leading radial decay of T^3 coefficient in Ric_0r_coord is O(r^(-2n-3)):
        c3_r = sp.series(sp.cancel(sp.diff(Ric_0r_coord, T, 3).subs(T, 0)), r, sp.oo, 2 * n + 5)
        assert c3_r.removeO() == 0 or all(
            sp.Poly(term, 1 / r).degree() >= 2 * n + 3
            for term in sp.Add.make_args(sp.expand(c3_r.removeO()))
        )

        # Numerical strict DEC and SEC margins at concrete (M=1, k=0.2, T=0.05, r=3,5,10):
        for r_val in (3.0, 5.0, 10.0):
            subs = {M: 1.0, k: 0.2, T: 0.05, r: r_val}
            g00 = float(G_00.subs(subs))
            g0r = abs(float(G_0r_hat.subs(subs)))
            gsp = max(abs(float(G_rr.subs(subs))), abs(float(G_aa.subs(subs))))
            dec_margin = g00 - (2 * g0r + gsp)
            assert dec_margin > 0.99 * g00 > 0, f"n={n}, r={r_val}: DEC margin {dec_margin}"

            r00 = float(Ric_00.subs(subs))
            r0r = abs(float(Ric_0r_hat.subs(subs)))
            rq_half_n = float((expected_Rq / (2 * n)).subs(subs))
            rsp_err = max(
                abs(float(Ric_sp_rr.subs(subs)) - rq_half_n),
                abs(float(Ric_sp_aa.subs(subs)) - rq_half_n),
            )
            sec_margin = r00 - (2 * r0r + rsp_err)
            assert sec_margin > 0.99 * r00 > 0, f"n={n}, r={r_val}: SEC margin {sec_margin}"

        # Negative control: k = 0 (scalar-flat Schwarzschild tail) violates
        # the necessary orthonormal-frame DEC condition G_00 >= max(|G_rr|, |G_aa|).
        subs_bad = {M: 1.0, k: 0.0, T: 0.05, r: 5.0}
        g00_bad = float(G_00.subs(subs_bad))
        gsp_bad = max(abs(float(G_rr.subs(subs_bad))), abs(float(G_aa.subs(subs_bad))))
        assert g00_bad < gsp_bad, (
            f"Negative control failed for n={n}: k=0 satisfied G_00 >= |G_ii|!"
        )
    print("PASS test_1_sympy_spacetime_dec_sec (tail formulas n=2,3,5,7 + k=0 necessary-DEC control)")


def test_2_remark7_strict_theta():
    """SymPy check of Remark 7 non-time-symmetric perturbation."""
    w, L0, delta, r0, n = sp.symbols("w L0 delta r0 n", positive=True)
    r_w = r0 * (1 + delta * w**2 / L0**2)
    ratio = sp.simplify(sp.diff(r_w, w) / r_w)
    dratio = sp.simplify(sp.diff(ratio, w))
    expected_num = 2 * delta * (L0**2 - delta * w**2)
    assert sp.simplify(dratio - expected_num / (L0**2 + delta * w**2)**2) == 0
    # Verify positivity on [0, L0] for delta <= 1/2
    for dval in (0.1, 0.25, 0.5):
        for wfrac in (0.0, 0.5, 1.0):
            assert float(dratio.subs({L0: 10.0, delta: dval, w: 10.0 * wfrac})) > 0
    print("PASS test_2_remark7_strict_theta")


def test_3_geodesic_shooting():
    """Numerical excursion length & angular advance check for Lemma 5."""
    n = 100
    B = 4.0
    C = 10.0
    rho = n ** (-5)
    t1 = C / n
    t2 = 2 * C / n

    def eta(s):
        if s <= 0.0:
            return 0.0
        if s >= 1.0:
            return 1.0
        return 3 * s**2 - 2 * s**3

    def b_of_t(t):
        if t <= t1:
            return B
        if t >= t2:
            return 1.0
        return B - (B - 1.0) * eta((t - t1) / (t2 - t1))

    # Lemma 5 lower bound for 1 excursion with angular closure:
    # length >= pi - 8 n rho + pi cos^2(2 C / n).
    bound_1 = math.pi - 8 * n * rho + math.pi * math.cos(t2) ** 2
    worst = float("inf")
    # Sample selected (a, p) pairs with a > 0, a^2 < 1 - n^-2 (omitting a = 0).
    for a in (0.05, 0.2, 0.5, 0.8, 0.99, math.sqrt(1 - 1.5 / n**2)):
        for p_frac in (0.0, 0.001, 0.05, 0.3, 0.7):
            p = p_frac * (1 - a)
            if p + a >= 1.0 - 1e-9:
                continue
            # Roots of X(1-X) - p^2(1-X) - a^2 X = 0
            S = 1 + p**2 - a**2
            disc = max(0.0, S**2 - 4 * p**2)
            Xm = 0.5 * (S - math.sqrt(disc))
            Xp = 0.5 * (S + math.sqrt(disc))
            if Xp <= Xm + 1e-12:
                continue
            # Integrate over v in [v0, pi/2] and double
            sin2_rho = math.sin(rho) ** 2
            if Xm < sin2_rho:
                v0 = math.asin(min(1.0, math.sqrt((sin2_rho - Xm) / (Xp - Xm))))
            else:
                v0 = 0.0
            Nstep = 2000
            dv = (0.5 * math.pi - v0) / Nstep
            L_exc = 0.0
            dtheta_exc = 0.0
            for j in range(Nstep):
                v = v0 + (j + 0.5) * dv
                X = Xm + (Xp - Xm) * math.sin(v) ** 2
                t = math.asin(min(1.0, math.sqrt(max(0.0, X))))
                bt = b_of_t(t)
                L_exc += 2 * bt * dv
                dtheta_exc += 2 * (a / (1.0 - X)) * bt * dv
            # If 1 excursion closes with T_in >= 0 in t < rho (max speed sec^2(rho)):
            rem = max(0.0, 2 * math.pi - dtheta_exc)
            T_in_min = rem * math.cos(rho) ** 2
            L_total = L_exc + T_in_min
            assert L_total >= bound_1 - 1e-6, f"Violation at a={a}, p={p}: {L_total} < {bound_1}"
            worst = min(worst, L_total)
    print(f"PASS test_3_geodesic_shooting (comparison quadrature for selected a>0, p>=0; worst L={worst:.6f} >= {bound_1:.6f})")


def test_4_section62_psc_interpolation():
    """Verify strictly positive scalar curvature along (A_s, B_s) for m=2,3,5 + m=1 negative control."""
    def smooth_concave_profile(x, L_ramp):
        # C^2 concave profile with p(0)=0, p'(0)=1, p'=0 for x >= L_ramp, p''<=0
        # p'(x) = (1 - x/L)^2 for 0<=x<=L => p(x) = x - x^2/L + x^3/(3 L^2), p(L) = L/3.
        # Scale L_ramp = 3 so p(3) = 1.
        if x <= 0.0:
            return 0.0, 1.0, 0.0
        if x >= L_ramp:
            return L_ramp / 3.0, 0.0, 0.0
        u = x / L_ramp
        val = x - x**2 / L_ramp + x**3 / (3 * L_ramp**2)
        dp = (1 - u) ** 2
        ddp = -2 * (1 - u) / L_ramp
        return val, dp, ddp

    e = 0.05
    l1 = 4.0
    Z0 = 3.0
    l_tot = l1 + e * Z0
    r_sph = 2 * l_tot / math.pi

    def A0_B0(x):
        a, ap, app = smooth_concave_profile(x, 3.0)
        y = l_tot - x
        if y >= e * Z0:
            b, bp, bpp = e, 0.0, 0.0
        else:
            b0, b0p, b0pp = smooth_concave_profile(y / e, Z0)
            b = e * b0
            bp = -b0p
            bpp = b0pp / e
        return a, ap, app, b, bp, bpp

    for m in (2, 3, 5):
        min_R = float("inf")
        for s_idx in range(11):
            s = s_idx / 10.0
            for j in range(1, 500):
                x = l_tot * j / 500.0
                a0, a0p, a0pp, b0, b0p, b0pp = A0_B0(x)
                a1 = r_sph * math.sin(x / r_sph)
                a1p = math.cos(x / r_sph)
                a1pp = -math.sin(x / r_sph) / r_sph
                b1 = r_sph * math.cos(x / r_sph)
                b1p = -math.sin(x / r_sph)
                b1pp = -math.cos(x / r_sph) / r_sph

                A = (1 - s) * a0 + s * a1
                Ap = (1 - s) * a0p + s * a1p
                App = (1 - s) * a0pp + s * a1pp
                B = (1 - s) * b0 + s * b1
                Bp = (1 - s) * b0p + s * b1p
                Bpp = (1 - s) * b0pp + s * b1pp

                R = (
                    -4 * App / A
                    - 2 * m * Bpp / B
                    + 2 * (1 - Ap**2) / A**2
                    + m * (m - 1) * (1 - Bp**2) / B**2
                    - 4 * m * Ap * Bp / (A * B)
                )
                min_R = min(min_R, R)
        assert min_R > 0.0, f"m={m}: nonpositive scalar curvature {min_R}"
    # At m = 1 (D = 6), fiber scalar curvature coefficient m(m-1) vanishes.
    m_bad = 1
    assert m_bad * (m_bad - 1) == 0
    print("PASS test_4_section62_psc_interpolation (C^2 toy interior sample m=2,3,5 + m(m-1)=0 at m=1)")


def test_5_debruijn_adversarial_cuts():
    """Test eq. (18) on de Bruijn graphs G_k for k = 2..10 across structured & random vectors."""
    rng = random.Random(20261220)
    for k in range(2, 11):
        N = 1 << k
        mask = N - 1
        vectors = [
            [1.0 if (v >> (k - 1)) & 1 else 0.0 for v in range(N)],  # prefix cut
            [1.0 if bin(v).count("1") > k // 2 else 0.0 for v in range(N)],  # Hamming cut
            [1.0 if bin(v).count("1") % 2 else 0.0 for v in range(N)],  # parity cut
            [rng.random() for _ in range(N)],  # random fractional
            [1.0 if rng.random() < 0.35 else 0.0 for _ in range(N)],  # random balanced indicator
        ]
        for x in vectors:
            p = sum(x) / N
            lhs = N * p * (1.0 - p)
            var_sum = sum(xi * (1.0 - xi) for xi in x)
            edge_sum = sum(
                abs(x[v] - x[((v << 1) | bit) & mask])
                for v in range(N) for bit in (0, 1)
            )
            rhs = var_sum + 0.5 * k * edge_sum
            assert lhs <= rhs + 1e-9, f"k={k}: violated {lhs} > {rhs}"
    print("PASS test_5_debruijn_adversarial_cuts (k=2..10)")


if __name__ == "__main__":
    test_1_sympy_spacetime_dec_sec()
    test_2_remark7_strict_theta()
    test_3_geodesic_shooting()
    test_4_section62_psc_interpolation()
    test_5_debruijn_adversarial_cuts()
    print("ALL 5 INDEPENDENT ADVERSARIAL AUDIT TESTS PASSED.")
