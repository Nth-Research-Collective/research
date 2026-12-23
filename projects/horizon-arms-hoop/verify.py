#!/usr/bin/env python3
"""Checks of the numerical constants.  Standard library only, exact rational arithmetic with
certified enclosures of the square roots and of pi.  The proofs in the paper do not depend on it."""
from fractions import Fraction as F
from math import isqrt
def sq(x, up, n=10**30):
    x = F(x); r = isqrt(x.numerator * n * n // x.denominator)
    return F(r + 1, n) if up else F(r, n)
PL, PH = F(314159265358979, 10**14), F(314159265358980, 10**14)
ok = True
def check(name, c):
    global ok; ok &= bool(c); print(("PASS  " if c else "FAIL  ") + name)
lo, hi = (lambda x: sq(x, False)), (lambda x: sq(x, True))
# Section 3: d/dx(x^(-1/2) h) >= pi x^(1/2) integrates to h >= (2 pi/3) x^2; equality case h = (2 pi/3)x^2 of (ode): 2x h' = h + 2 pi x^2
check("extremal h=(2pi/3)x^2 solves 2x h' = h + 2 pi x^2 (coefficients of pi x^2)", 2 * 2 * F(2, 3) == F(2, 3) + 2)
for c in (F(1, 10), F(1, 2), F(1), F(3)):
    k = 2 * c / (1 + 2 * c)
    check(f"weaker condition c={c}: 2c*2k = (2c-1)k + 2c", 2 * c * 2 * k == (2 * c - 1) * k + 2 * c)
check("R <= sqrt(1+3/(2pi)) a < 1.2156 a", hi(1 + 3 / (2 * PL)) < F(12156, 10000))
C0 = hi(9 + 3 / (2 * PL))
check("C0 = sqrt(9+3/(2pi)) < 3.0786, and C0 > 3", 3 < C0 < F(30786, 10000))
# Lemma (levels): lower bounds for the area, in units of X^2, for (alpha,beta) = (1/2,1/2) and (2/3,1)
def integral(c0, c1, a, b): return c0 * (b - a) + c1 * (b * b - a * a) / 2      # of c0 + c1 v over [a,b]
for al, be, val in ((F(1, 2), F(1, 2), F(1, 4)), (F(2, 3), F(1), F(3, 20))):
    v = (1 / al - 1 / be) / 2 / (2 / al + 2 / be)                               # where (1/2-2v)/al = (1/2+2v)/be
    left = integral(1 / be / 2, 2 / be, F(0), v) + integral(1 / al / 2, -2 / al, v, F(1, 4))
    right = integral(1 / be / 2, -2 / be, F(0), F(1, 4))
    check(f"level lemma ({al},{be}): crossover v={v}, left {left} + right {right} = {val}", left + right == val)
# geometric series: 1/(1-1/sqrt2) = 2+sqrt2, sqrt12 = 2 sqrt3
check("(2+r)(1-r/2) = (4-r^2)/2 = 1 for r = sqrt2", F(4 - 2, 2) == 1)
K0 = hi(F(20, 3)) * (2 + hi(2))
check("K0 = sqrt(20/3) (2+sqrt2) < 8.8155", K0 < F(88155, 10000))
H = 2 + K0 + 2 * C0
check("2 C0 < 6.1572, 2+K0+2C0 < 16.9727 < 16.975 < 16.98", 2 * C0 < F(61572, 10000) and H < F(169727, 10000))
check("16.98 sqrt(16 pi) < 121", F(1698, 100) * hi(16 * PH) < 121)
check("C0 sqrt(16 pi) < 21.9", C0 * hi(16 * PH) < F(219, 10))
check("sqrt(32 sqrt3 pi) > 13.19 > 4 pi", lo(32 * lo(3) * PL) > F(1319, 100) > 4 * PH)
check("doubled equilateral triangle of side 1: length^2/area = 3/(sqrt3/2) = 2 sqrt3, squared 12", F(9) / (F(3, 4)) == 12)
check("5D example: sqrt2 + 8 sqrt2 <= 14", 9 * hi(2) <= 14)
def q2(th, x): return th ** 4 / x                   # q^2 at rho = x rho0, with q = sin^2 (rho0/rho)^(1/2)
check("5D example: q = 1 at rho = rho0 sin^4", all(q2(th, th ** 4) == 1 for th in (F(1, 10), F(1, 3))))
check("positive curvature: pi sqrt(16 pi) < 22.3 < 8 pi", PH * hi(16 * PH) < F(223, 10) < 8 * PL)
print("ALL PASS" if ok else "SOME CHECK FAILED"); raise SystemExit(0 if ok else 1)
