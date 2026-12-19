#!/usr/bin/env python3
"""Exact two-edge checks in the actual continuous models. No sampling.

For both graphs all distinct perfect matchings are disjoint. Their costs
are independent s*Gamma(2,1). Let G be second-best minus best and t>=0.
The penalized increment is E min(t,G), the optimizer changes both edges
with probability Pr(G<t), and its excess is E[G 1_{G<t}].
Polynomials are coefficient lists, indexed from the constant term.
"""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks")


def moments(j, rate):
    # integral x^j exp(-rate*x) dx from zero to infinity
    return Q(factorial(j), rate ** (j + 1))


def check(bip):
    vertices = range(4)
    edges = [e for e in combinations(vertices, 2) if not bip or e[0] < 2 <= e[1]]
    perfect = [set(p) for p in combinations(edges, 2) if len(set().union(*p)) == 4]
    assert all(not (a & b) for a, b in combinations(perfect, 2))
    r = len(perfect)
    s = (2 if bip else 4) // 2
    assert (r, s) in ((2, 1), (3, 2)) and (r-1) == s
    # Integrate over the minimum divided by s. The rest must exceed x+t/s.
    # Pr(G>t) = exp(-t)*r*integral x exp(-r*x) (1+x+t/s)^(r-1) dx.
    surv = [Q(0)] * r
    for j in range(r):
        for k in range(r-j):
            surv[j] += (r * comb(r-1, j) * comb(r-1-j, k)
                        * moments(1+k, r) / s**j)
    expected = [1,Q(1,2)] if bip else [1,Q(5,9),Q(1,12)]
    assert surv == expected

    # Direct joint density of first and second. The second has density
    # proportional to (x+t/s) and the r-2 others are above it.
    dens = [Q(0)] * r
    for j in range(r-1):
        for k in range(r-1-j):
            scale = Q(r*(r-1)*comb(r-2,j)*comb(r-2-j,k), s**(j+1))
            dens[j] += scale * moments(2+k, r)
            dens[j+1] += scale * moments(1+k, r) / s
    derivative = [(j+1)*surv[j+1] for j in range(r-1)] + [0]
    assert dens == [a-b for a,b in zip(surv, derivative)]
    assert min(dens) > 0  # continuous strictly increasing disagreement
    assert sum(dens[j]*factorial(j) for j in range(r)) == 1

    def integral(poly):
        # Return (constant, polynomial) for the integral on [0,t] of
        # exp(-x)*poly(x), represented by constant - exp(-t)*polynomial(t).
        result = [Q(0)] * len(poly)
        for j in reversed(range(len(poly))):
            result[j] = poly[j] + ((j+1)*result[j+1] if j+1 < len(poly) else 0)
        return result[0], result

    limit, increment = integral(surv)
    endpoint, primal = integral([0] + dens)
    # Equality for every t at delta=1-exp(-t)*surv(t), then as t increases
    # to infinity. The input is continuous, even at a fixed penalty.
    assert limit == endpoint
    assert primal == [a+b for a,b in zip(increment+[0], [0]+surv)]
    name = 'K2,2' if bip else 'K4'
    print(f"{name} PASS  Pr(G>t)=exp(-t)*P(t)  coefficients="
          + ','.join(map(str,surv)) + f"  E[G]={limit}")


if __name__ == "__main__":
    check(True)
    check(False)
