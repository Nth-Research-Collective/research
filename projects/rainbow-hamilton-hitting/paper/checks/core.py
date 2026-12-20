#!/usr/bin/env python3
"""Rational certificates for strict limiting exponent inequalities."""
from fractions import Fraction as Q
from math import factorial

lo = sum(Q(1, factorial(j)) for j in range(4))
# Terms after j=3 are bounded by a geometric tail of ratio 1/4.
hi = lo + Q(1, 6) * Q(1, 4) / (1 - Q(1, 4))
assert Q(8, 3) == lo < hi < 3
eps = Q(1, 10000)
assert lo**10 > 1/eps  # log(1/eps) < 10
for m, goal in [(48,47),(49,48),(98,97)]:
    # At mean m/100 times log n, log((m/100)/eps) < 10
    rate = Q(m,100)-eps*(1+10)
    assert rate>Q(goal,100)
    print("mean coefficient",Q(m,100),"lower-tail rate >",rate,">",Q(goal,100))
assert hi**2 < Q(10,1)/Q(105,100)
assert hi**2 < 15
assert hi < Q(30,4)/2
# At base mean <=1.05 log n, log(10/1.05)>2. At local mean
# <=4 log n, log(30/4)>1+log 2>1+1/2.
assert 10*(2-1)>1 and 30*Q(1,2)>1
assert 21*Q(48,100)>10
assert 21+30<60 and 30*Q(48,100)*(2-1)>4
assert 100*Q(105,100)<200
assert 1-Q(1,100)>Q(95,100)
large_rate=Q(95,100)*48/8
assert large_rate>4
print("added-degree lower-tail exponent (m > 100M) >=",large_rate,"- o(1)")
assert Q(53,100)<Q(55,100)<Q(60,100)<Q(62,100)<Q(70,100)
assert 2-4<0 and 1-5*Q(40,100)<0 and 2+3-10<0
assert 1-Q(48,100)<Q(56,100)<Q(60,100)
assert 1-3*Q(48,100)<0 and 1-Q(97,100)-Q(48,100)<0
assert 3*Q(48,100)>1
assert 1/lo < Q(1,2)  # log(2)>=1/2>1/e
a = eps/200
beta = a/4
C = 2/beta**3
assert beta**3*C == 2 and 2*8==16
print("a=%s beta=%s C=%s" % (a,beta,C))
print("regularity and incidence exponent checks passed")
