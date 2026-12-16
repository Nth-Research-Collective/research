#!/usr/bin/env python3
"""Rational controls for the binary energy strip and a missing boundary trace."""

from fractions import Fraction as Q

assert (Q(2)*2)**2 * 2 < 6**2  # 2*(1/2)^(-3/2) < 6.
assert 6*7*4 == 168
assert Q(64**2,3) < 40**2
for z in [Q(0),Q(1,2),Q(4),Q(10**30)]:
    assert (z+z**3/3)**2 <= (1+z*z)**3
print("Binary density, strip flux coefficient and torque loss pass")

r = Q(1,4)
for n in [0,1,7,40]:
    end_hi,end_lo = r**(2*n),r**(2*n+1)
    high = (1-r)*end_hi/(1-r*r)
    low = (1-r)*r*r*end_hi/(1-r*r)
    assert high/end_hi == Q(4,5)
    assert low/end_lo == Q(1,5)
print("Open alternating tag: exact layer means 4/5 and 1/5")
