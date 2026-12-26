"""Independent exact recomputation of the finite calculation in arXiv:2610.00127, Appendix A.

Question: do the three polynomial inequalities p_U > 0, p_C > 0, N_f > 0 of Lemma A.2
hold, and is the table of integer Bernstein bounds correct?  All arithmetic is over Q.
Run:  python3 lopatto_appendix_a.py     (about one second; needs sympy)
Not covered: the analytic argument that reduces the theorem to these inequalities.
"""
from math import comb
import sympy as sp
R = sp.Rational
r, q, m, g, z1, z2 = sp.symbols('r q mu g z1 z2')
lam = sp.symbols('lV lC l1 l2 l3')

def bern1(p, z, n):
    a = sp.Poly(p, z).all_coeffs()[::-1]; a += [0]*(n+1-len(a)); assert len(a) == n+1
    return [sum(a[k]*R(comb(i, k), comb(n, k)) for k in range(i+1)) for i in range(n+1)]

# ---- the two Gaussian polynomials, from (mc-uniform-poly) and (gaussian-d-polynomial)
NU, HU = r*(105+55*r**2), 105+90*r**2+9*r**4
AU = (1-r**2)**2*HU + 2*(1-r**4)*NU
BU = ((1-r**2)**2+2*r*(1+r**2))*HU
DU, ZU = (1-r**2)**2, R(338, 625)*r**2
num = sp.expand(AU*(6*DU**2+2*ZU*DU)-BU*(6*DU**2-4*ZU*DU+ZU**2))
pU, rem = sp.div(num, r**2, r); assert rem == 0 and sp.degree(pU, r) == 13
AC, BC = R(40, 51)*(1+q**2)-q**3, 1+4*q**2-q**4
K = R(13, 100)*(1-q**2)*(1-R(51, 100)*q**2)
pC = sp.expand(4*AC*(q**3+K*q**2+K**2*q/2+K**3/6)-BC*q**2); assert sp.degree(pC, q) == 15

def quotient(p, x, c):
    p0, p1 = p.subs(x, c), sp.diff(p, x).subs(x, c)
    Q, rem = sp.div(sp.expand(p-p0-p1*(x-c)), sp.expand((x-c)**2), x); assert rem == 0
    return p0, p1, Q
u0, u1, QU = quotient(pU, r, R(4, 9)); c0, c1, QC = quotient(pC, q, R(1, 7))
bU = bern1(sp.expand(QU.subs(r, 3*z1/5)), z1, 11)
bC = bern1(sp.expand(QC.subs(q, 13*z1/50)), z1, 13)
print('centre values', float(u0), float(u1), float(c0), float(c1))
assert u0 > R(3, 4) and abs(u1) < 5 and c0 > R(1, 10000) and abs(c1) < R(1, 5000)
tU = [1731, 1879, 2013, 2128, 2217, 2273, 2285, 2244, 2140, 1965, 1721, 1422]            # printed table
tC = [49, 89, 125, 159, 190, 217, 242, 264, 283, 300, 313, 324, 332, 336]
assert len(bU) == len(tU) and all(b >= t for b, t in zip(bU, tU)) and min(tU) > 1000
assert len(bC) == len(tC) and all(1000*b >= t for b, t in zip(bC, tC)) and min(tC) > 40
print('floor bU     ', [int(sp.floor(b)) for b in bU])
print('floor 1000 bC', [int(sp.floor(1000*b)) for b in bC])
# completing the square: min of c0 + c1 t + B t^2 is c0 - c1^2/(4B)
assert u0-u1**2/(4*min(bU)) > 0 and c0-c1**2/(4*min(bC)) > 0

# ---- the discriminant polynomial N_f.  Multipliers are SOLVED from the four
# cancellation equations, not copied, and then compared with the printed formulas.
lV, lC, l1, l2, l3 = lam
kap = R(169, 625); Lam = R(169, 25)*l1+R(49, 4)*l2
eqs = [(25-20*m)*lV+Lam+100*l2-2, (16-20/m)*lV-lC+36*l1+l3-3,
       (80*m-99)*lV+49*l1-279*l2+l3/9+(kap-4)*Lam, (90-80*m)*lV-R(364, 5)*l1+96*l2+8*Lam]
L2 = (24-31*m)/2250
sol = {k: sp.factor(v) for k, v in sp.solve([e.subs(l2, L2) for e in eqs], [lV, lC, l1, l3], dict=True)[0].items()}
sol[l2] = L2; D0 = 207-176*m
P3 = 218058730848*m**3-299524062427*m**2+115931336840*m-291720000
P2 = 28181247872*m**2-36876645103*m+12396836760
printed = {lV: (203453*m+4488)/(22500*D0), lC: P3/(73125000*m*D0),
           l1: (111576-29909*m-63240*m**2)/(4680*D0), l3: P2/(8125000*D0)}
for k, v in printed.items(): assert sp.simplify(sol[k]-v) == 0, k
Lam = sp.together(Lam.subs(sol)); LV, LC, L1 = sol[lV], sol[lC], sol[l1]
k = (1-m)/m
Qs = (R(49, 20)-2*m)*(m-2*g)*(1+g)/(2*m**2)
A = 2+20*m*LV-Lam; B = 5*LV+90*L2
C0 = -9+20*m*LV*(k**2-Qs)+R(507, 10)*L1+R(931, 8)*L2
PR = -218058730848*m**3+580543404659*m**2-492344180708*m+135174628560
RR = PR/(73125000*D0)+2*LC*(m/2-g)
Cd = C0+(3+8*m-8*g)/50*RR
xi, gam, a0, ell = (1+g)/m, 4-m, 1-m/4-g/2, R(10, 3)
fa = (ell-Lam*xi)/(2*kap); fb = Lam*(xi/2-R(1, 4))-ell*xi/gam; fc = ell*a0+Cd-(ell-B)**2/(4*A)
PA = 218240*m**2-222187*m+203208; assert sp.simplify(A-PA/(900*D0)) == 0
N = sp.cancel(sp.together((4*fa*fc-fb**2)*17795700000000*m**2*(m-4)**2*(176*m-207)**2*PA))
assert sp.denom(N) == 1
N = sp.Poly(sp.expand(N), m, g)
assert all(c.is_integer for c in N.coeffs()) and (N.degree(m), N.degree(g)) == (10, 3)
muz = R(11, 20)+R(7, 40)*z1
H = sp.Poly(sp.expand(N.as_expr().subs({g: muz*z2/2, m: muz}, simultaneous=True))/sp.Integer(10)**21, z1, z2)
assert (H.degree(z1), H.degree(z2)) == (12, 3)
a = [[H.coeff_monomial(z1**i*z2**j) for j in range(4)] for i in range(13)]
rows = [3]*10+[5, 6, 9]; table = [4355, 4993, 4752, 4288, 3753, 3162, 2526, 1848, 1126, 354, 317, 218, 6]
count = 0; mins = []
for i, n in enumerate(rows):
    beta = [sum(a[kk][l]*R(comb(i, kk), comb(12, kk))*R(comb(j, l), comb(n, l))
                for kk in range(i+1) for l in range(min(j, 3)+1)) for j in range(n+1)]
    count += len(beta); mins.append(int(sp.floor(100*min(beta)))); assert min(beta) > 0
print('floor 100 min_j beta_ij', mins); assert all(x >= t for x, t in zip(mins, table)) and count == 63
# signs used in Lemma A (multipliers, R, A, Lambda) on [11/20, 29/40]
box = lambda p: bern1(sp.expand(p.subs(m, muz)), z1, max(4, sp.degree(p, m)))
for name, p in [('P3', P3), ('P2', P2), ('PR', PR), ('l1 num', 111576-29909*m-63240*m**2),
                ('11/10-Lambda', 277388*m**2-416087*m+177690), ('A-9/10', PA-R(9, 10)*900*D0)]:
    assert min(box(p)) > 0, name
print('all exact comparisons hold')
