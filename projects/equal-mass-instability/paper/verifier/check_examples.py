"""Exact rational verification of worked examples and the unequal-mass corollary.

Python 3 standard library only.
1. n = 3 equilateral triangle: exact traces tr(A) = 2, tr(A^2) = 11/2, T_1 = 2, T_2 = -7.
2. n = 8 centered regular heptagon (1 + 7-gon): exact algebraic bracket showing
   sum_{i<j} r_{ij}^{-3} in (6.19941314, 6.19941315) < 6.5, so T_1 > 0 holds.
3. Unequal-mass corollary for n >= 10: exact verification of the s = 10 weighted Bessel
   bound n * max_i(m_i) / sum_j(m_j) > 290*n / (200*n + 863) >= 2900/2863.
"""
from fractions import Fraction as F
from math import comb, isqrt


def check_equilateral_n3():
    n = 3
    m = comb(n, 2)
    r_m3 = F(1, 3)
    trA = 2 * m * r_m3
    # 3 unordered pairs, 6 ordered triples with cos(pi/3) = 1/2
    trA2 = m * 20 * (r_m3 ** 2) + 6 * (9 * F(1, 4) - 4) * (r_m3 ** 2)
    T1 = 2 * (2 * n - 3 - trA)
    T2 = 2 * (trA2 - 6 * trA + 2 * n - 3)
    assert trA == 2 and trA2 == F(11, 2)
    assert T1 == 2 and T2 == -7
    print(f"n=3 equilateral: tr(A)={trA}, tr(A^2)={trA2}, T_1={T1} > 0, T_2={T2} < 0")


def check_centered_heptagon_n8():
    # Chords b_j = 2 sin(pi j / 7), j=1,2,3; y_j = b_j^2 are the roots of y^3 - 7 y^2 + 14 y - 7 = 0.
    def poly(y):
        return y ** 3 - 7 * y ** 2 + 14 * y - 7

    brackets = [(F(7, 10), F(8, 10)), (F(24, 10), F(25, 10)), (F(38, 10), F(39, 10))]
    roots_y = []
    for lo, hi in brackets:
        plo, phi = poly(lo), poly(hi)
        assert plo * phi < 0
        for _ in range(60):
            mid = (lo + hi) / 2
            pm = poly(mid)
            if plo * pm <= 0:
                hi, phi = mid, pm
            else:
                lo, plo = mid, pm
        roots_y.append((lo, hi))
    assert sum(lo for lo, _ in roots_y) < 7 < sum(hi for _, hi in roots_y)

    scale = 10 ** 15
    b_bounds = []
    for lo, hi in roots_y:
        blo = F(isqrt(int(lo * scale * scale)), scale)
        bhi = F(isqrt(int(hi * scale * scale)) + 1, scale)
        assert blo * blo <= lo and hi <= bhi * bhi
        b_bounds.append((blo, bhi))

    R3_lo = 1 + sum(1 / bhi for _, bhi in b_bounds)
    R3_hi = 1 + sum(1 / blo for blo, _ in b_bounds)
    num_lo = 7 * (1 + sum(1 / (bhi ** 3) for _, bhi in b_bounds))
    num_hi = 7 * (1 + sum(1 / (blo ** 3) for blo, _ in b_bounds))
    s_lo = num_lo / R3_hi
    s_hi = num_hi / R3_lo
    assert F(619941314, 10 ** 8) < s_lo < s_hi < F(619941315, 10 ** 8) < F(13, 2)
    print(f"n=8 centered 7-gon: sum r^-3 in ({float(s_lo):.10f}, {float(s_hi):.10f}) < 6.5 (T_1 > 0)")


def check_unequal_mass_bound():
    # From s=10 kernel: beta = 290/1000, sum c_k = (641+232)/1000 = 873/1000.
    beta = F(290, 1000)
    csum = F(641 + 232, 1000)
    # 0 < ((2n - 3)/10 + beta + csum) * P - beta  =>  P > 290 / (200*n + 863)
    coeff_const = -F(3, 10) + beta + csum
    assert coeff_const == F(863, 1000)
    # At n = 10: n * P > 2900 / 2863; for n >= 10, 290*n / (200*n + 863) increases with n
    # since derivative has numerator 290 * 863 > 0.
    bound_10 = F(290 * 10, 200 * 10 + 863)
    assert bound_10 == F(2900, 2863) and bound_10 > 1
    print(f"Unequal-mass n>=10 bound: n*P > 290n/(200n+863) >= {bound_10} ({float(bound_10):.6f})")


def main():
    check_equilateral_n3()
    check_centered_heptagon_n8()
    check_unequal_mass_bound()
    print("All worked examples and corollary constants verified.")


if __name__ == "__main__":
    main()
