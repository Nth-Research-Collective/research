"""Independent check of the full-count asymptotic in Section 7.
Standard library only. Edge colours distinguish parallel copies.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial, pi, sqrt


def count(n):
    # Base is two vertices joined by three parallel edges. A Hamilton cycle
    # in the lift is an undirected alternating cyclic order with a proper
    # cyclic three-colouring of its edges. Each colour must be contained
    # in its own uniform perfect matching. Fix the initial colour to zero.
    f = [factorial(i) for i in range(n+1)]
    dp = {(1, 0, 0): 1}
    for length in range(1, 2*n):
        out = defaultdict(int)
        for (i, j, last), w in dp.items():
            for new in range(3):
                if last != new:
                    out[i+(new == 0),j+(new == 1),new] += w
        dp = out
    assert 3*sum(w for (i,j,c),w in dp.items() if c) == 2**(2*n)+2
    total = 0
    for (i,j,last), w in dp.items():
        if last:
            k = 2*n-i-j
            assert 0 <= max(i,j,k) <= n
            total += 3*w*f[n-i]*f[n-j]*f[n-k]
    # n!^2/(2n) orders, times the numerator above divided by n!^3
    return Q(total, 2*n*f[n])


def covers(n):
    # The inventory on the two-vertex base records the three omission
    # counts i,j,k. On K4 opposite edges have equal omission counts.
    # The fixed-inventory expectation for K4 is the square of that for
    # two vertices. Sum both sets of multinomial terms exactly.
    f = [factorial(i) for i in range(n+1)]
    num = sq = 0
    for i in range(n+1):
        for j in range(n+1-i):
            k = n-i-j
            a = f[n-i]*f[n-j]*f[n-k]
            b = f[i]*f[j]*f[k]
            assert not a % b
            num += a//b
            sq += (a//b)**2
    return Q(num,f[n]), Q(sq,f[n]**2)


if __name__ == '__main__':
    assert count(2) == 3
    print("Exact finite expectations divided by proposed asymptotic equivalents")
    print("n    three parallel edges (Hamilton, all covers)    K4 (all covers)")
    for n in (2, 8, 32, 64, 100):
        h = count(n)
        y, k = covers(n)
        base = Q(4,3)**n
        # For the two-vertex base: V=2 sqrt(3), restricted Hessian
        # eigenvalues 3/4 twice, det'(I-P)=9/8, C=4 sqrt(2)/(3 sqrt(3)).
        # For K4: V=4 sqrt(3), same eigenvalues, C=8/(3 sqrt(3)).
        rh = float(h/base)*sqrt(3)/pi
        ry = float(y/base)*3*sqrt(3)/(8*sqrt(pi*n))
        rk = float(k/base**2)*3*sqrt(3)/8
        print(f"{n:3}              {rh:.8f}   {ry:.8f}               {rk:.8f}")
        if n == 100:
            assert all(abs(r-1)<.03 for r in (rh,ry,rk))
