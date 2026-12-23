"""Exact algebraic and finite audits for Large Delays. No random trials.

The infinite-past and limit arguments are in the paper. This file checks
ordered-vector updates, half-load geometry, the transition exponents,
and constants. Uses only the Python standard library.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import factorial

def step(w,b,a):
    return sorted(max(0,j-a) for j in (w[0]+b,*w[1:]))

def below(x,y):
    return len(x)==len(y) and all(i<=j for i,j in zip(x,y))

def one_step():
    n=0
    for s in range(1,7):
        for w in combinations_with_replacement(range(5),s):
            for a,b in product(range(4),range(6)):
                v=step(w,b,a)
                assert v[-1]-v[0]<=max(b,w[-1]-w[0])
                for l in range(1,s+1):
                    assert below(v[:l],step(w[:l],b,a))
                    for r in range(1,l+1):
                        t=w[l-r:l]
                        assert below(v[l-r:l],step(t,b,a))
                        if l>r:
                            assert below(v[l-1-r:l-1],step(t,0,a))
                        n+=1
    return n

def pooling():
    count=0
    for k in (1,2,3,4):
        for path in product(((0,0),(0,1),(2,0),(1,2),(5,1),(1,1)),repeat=5):
            w=[0]*k
            r=mx=0
            for b,a in path:
                w=step(w,b,a)
                r=max(0,r+b-k*a)
                mx=max(mx,b)
                assert r<=sum(w)<=r+(k-1)*mx
                count+=1
    return count

def fluid(w,t,rho):
    # Exact water level by enumeration of the active set.
    w=sorted(w)
    for j in range(1,len(w)+1):
        y=F(sum(w[:j])+rho*t,j)
        if j==len(w) or y<=w[j]:
            assert sum(max(0,y-a) for a in w)==rho*t
            return [max(a,t,y)-t for a in w]

def geometry():
    n=0
    for b,w,v in product(range(1,32),range(32),range(32)):
        b,w,v=F(b,4),F(w,4),F(v,4)
        assert (fluid([w,v],b,1)[0]>1)==(w>1 and v>1 and b<w+v-2)
        n+=1
    for k in range(1,11):
        for b in range(1,12):
            assert fluid([b]+[0]*(k-1),b,k)==[F(b,k)]*k
    return n

def constants():
    # C2: split w+v-2 into w-1 and v-1, integrate power monomials.
    # Check rational identities by clearing denominators, then use more
    # points than the degrees of the resulting polynomials.
    for u in map(F,range(3,11)):
        z=u-1
        w0,w1=1/(u-1),1/(u-2)-1/(u-1)
        v0,v1=u/u,u/(u-1)-1
        assert w1*v0+w0*v1==1/(z*(z-1))+1/z**2
    for m in range(1,11):
        for beta in (F(1,m),F(1,2*m),F(9,7),F(3,4),F(2)):
            p=m*beta
            d=min(2,1+beta)
            assert beta*(m+1)-(1+beta)*p==beta*(1-p)
            if p>1 and m>1:
                assert d*p>(m+1)*beta
            assert 1/(factorial(m-1)*beta**(m-1))/p==1/(factorial(m)*beta**m)
            if p==1:
                assert (d==2)==(m==1)
    # alpha=2: V(x)~2c log x and log(T/x)~log x. Coefficients in
    # units of log(x)/x^2 are homogeneous polynomials of degree two.
    for c in (F(1),F(2),F(1,3)):
        v=2*c
        assert c*c+c*v==3*c**2

if __name__=='__main__':
    print('PASS: ordered-list comparisons:', one_step())
    print('PASS: suffix-work bounds:',pooling())
    print('PASS: fluid regions:',geometry())
    constants()
    print('PASS: C2, factorial weights, regime exponents, boundary coefficient')
