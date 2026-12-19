#!/usr/bin/env python3
"""Exact rational checks for all fixed numerical choices of the proof.

Symbolic bounds in the manuscript use the usual monotone inequalities. Here
2 < e < 3, log 2 > 1/2, log 2 < 3/4, and log 4 > 1 follow from the
exponential series. No floating point or asymptotic cutoff is fitted.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise SystemExit("Assertions must be enabled")
def power(i):
    return Q(2)**i

e_lo = sum(Q(1,factorial(i)) for i in range(5))
# Beyond 1/5!, successive ratios are at most 1/6.
e_hi = e_lo + Q(1,factorial(5))*Q(6,5)
assert 2 < e_lo < e_hi < 3 and e_hi < 4
assert 2 < 1+Q(3,4)+Q(3,4)**2/2
assert Q(3,4)/2 <= Q(1,2)-Q(1,8)
# With t=n/16 the largest t/(n-i) is at most 1/8.
assert 2*Q(1,16) <= Q(1,2)
assert Q(1,2)/16-2*Q(1,16)**2 >= Q(1,64)
# For n >= 40 these are fractions of guaranteed low/half/middle ranks.
assert Q(1,4)-Q(1,40) >= Q(1,5)
assert (Q(1,2)-Q(1,40))/4 >= Q(1,10)
assert (Q(1,4)-Q(1,40))/4 >= Q(1,20)
assert 5*4 == 20 and 20*5 == 100
assert Q(1,2)*4 == 2
# If t >= 256 sqrt(np) and t <= n then p/t <= 1/256^2.
assert Q(1,64) < Q(1,3)*Q(1,10)/2
assert Q(1,64)-Q(1,256**2) >= Q(1,128)
assert Q(1,128)*Q(1,4) == Q(1,512)
assert 256**2//1024 >= 2
assert 3*10*8 == 240 and 1024*8 == 8192 and 240 <= 8192
assert 8192*2*2 == 32768 and 256**2+32768 < 512**2
eta, c0 = power(-26), power(-64)
# Check both bases after squaring, and 2*sqrt(c0) <= eta/2.
assert (e_hi**2*512*c0)**2 < eta**3/16
assert 512**2*2*eta < Q(1,16)
assert 4*c0 < eta**2/4
print("PASS  Minorization, collision tail, moment and simplex constants")
theta = power(-20)
xi = theta/8192
zeta = xi/6400
H = 2048
assert 10*4+1+Q(1,H) <= 50
assert 4*20*50 + 8*100 == 4800
assert 4800*theta < Q(1,100)
assert Q(H-1,H)*Q(1,20) >= Q(1,21)
assert 64 >= 2*21 and 8*21 <= 200
assert Q(H,200) >= 10 and Q(1,100)+2/e_lo**10 < Q(1,2)
assert Q(1,128)*Q(1,2)*Q(1,4)*theta/2 == 4*xi
assert 5*xi/100 == xi/20 and e_hi/10 < 1
assert Q(1,64)*xi/100 == zeta
# R >= 8/xi for discarding a group and flooring M.
assert xi/2-xi/8 >= xi/4 and xi/4-xi/8 >= xi/8
D = power(14)/(zeta*xi)
assert 20**2*8 == 3200
assert zeta*D*xi/3200 >= 3
assert 1-4*Q(1,10) >= Q(1,2)
alpha = xi*theta/64
delta = alpha/4096
assert xi*theta/32 == 2*alpha
assert alpha/delta >= 2048
# H >= b0 sqrt(n)/2 and M >= xi R/8 for R >= 8/xi.
assert Q(1,2)**(-2) == 4 and Q(1,2)*Q(1,8) == Q(1,16)
assert Q(1,2)*Q(1,2) == Q(1,4)
print("PASS  Uniform spine, entrance, zero-shift link and cycle constants")
D0 = power(20)
assert 1-Q(21,100) >= Q(1,2)
assert D0/4 > 2 and D0/32-21 > 12
# log(200 e) < 9 follows from e > 2
assert 2**8 > 200 and D0/400 > 2 and D0/3200-2*9 > 10
assert 20-8 >= 12 and 12//2 >= 1
# 2 ceil(log2(h/r))+1 <= 4 log(N/r)+3 <= 5 L_r
assert 2/Q(1,2) <= 5 and 2+1 <= 5
assert 5*4 <= 40 and 10*4 <= 40 and 40*(1+2+2)==200
B0=200*D0
c=c0/8
C=max(8*8*theta*D/alpha**3,B0/delta**3)
assert c==power(-67) and 0<c<C
# The bill for completion failure is O(N^{-3}). The slowest
# prescribed cost scale is at least N^{-3/2} for w_N >= 1.
assert 2-Q(10,2) == -3 < -Q(3,2)
# For kappa*z >= 1 the ratio of consecutive series terms is at
# most 8 exp(-3), and the first term is 8 exp(-kappa*z).
assert 8/e_lo**3 < Q(1,2)
# At x=sqrt(lambda/(3c)), (lambda*x-c*x^3)/lambda^(3/2)=2/(3 sqrt(3c)).
assert (1-Q(1,3))**2/(3*c)==Q(4,27)/c
print("PASS  Expansion, forest growth, completion and final constants")
for name, value in [('eta',eta),('c0',c0),('theta',theta),('xi',xi),('zeta',zeta),
                    ('D',D),('alpha',alpha),('delta_star',delta),('D0',D0),
                    ('B0',B0),('c',c),('C_plus',C),
                    ('AB_lower',4*c),('AB_upper',4*C)]:
    print(f"{name} = {value}")
