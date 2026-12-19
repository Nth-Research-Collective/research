#!/usr/bin/env python3
"""Directed integer-interval proof for the cubic coefficient. No dependencies.
An interval (L,U) denotes [L/2**BITS,U/2**BITS]. Taylor coefficients
include the step size. Every operation encloses the real operation.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

BITS = 192
S = 1 << BITS
N = 128                 # inverse time step
DEG = 46
STEPS = 13*N//2         # endpoint 6.5
# On the step tube the four components are bounded by 9. Coefficient
# order k at any point on that tube is bounded by 9*19**k (k>=1).
TAIL = (9*19**(DEG+1)*S+N**(DEG+1)-1)//N**(DEG+1)


def box(r):
    x = F(r)*S
    return x.numerator//x.denominator, -((-x.numerator)//x.denominator)


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def sub(x,y):
    return x[0]-y[1], x[1]-y[0]


def div(x,d):
    assert d > 0
    return x[0]//d, -((-x[1])//d)


def mul(x,y):
    a,b=x
    c,d=y
    p,q,r,s=a*c,a*d,b*c,b*d
    return min(p,q,r,s)//S, -((-max(p,q,r,s))//S)


def conv(x,y,n):
    # Accumulate before rounding, with denominator S*S.
    lo=hi=0
    for j in range(n+1):
        a,b=x[j]
        c,d=y[n-j]
        p,q,r,s=a*c,a*d,b*c,b*d
        lo+=min(p,q,r,s)
        hi+=max(p,q,r,s)
    return lo//S, -((-hi)//S)


def total(xs):
    return sum(z[0] for z in xs)-TAIL, sum(z[1] for z in xs)+TAIL


def step(state):
    p,q,h,k,j=([s] for s in state)
    # A tube of radius 1/2 about each starting coordinate is valid:
    # all four coordinates stay below 9 in absolute value there, h,k
    # below 5/2. Every derivative of the first four is at most 54.
    assert all(max(abs(a),abs(b)) <= 8*S for a,b in state[:2])
    assert all(max(abs(a),abs(b)) <= 2*S for a,b in state[2:4])
    assert k[0][0] > S//2 and 2*54 < N
    r=[]
    for n in range(DEG):
        d=(n+1)*N
        r.append(add(p[n],q[n]))
        p.append(div((-h[n][1],-h[n][0]),d))
        q.append(div(k[n],d))
        h.append(div(sub(p[n],conv(h,r,n)),d))
        k.append(div(sub(conv(k,r,n),q[n]),d))
        j.append(div(conv(p,q,n),d))
    return tuple(map(total,(p,q,h,k,j)))


def show(x,n=17):
    unit=10**n
    def fmt(v):
        return ('-' if v<0 else '')+str(abs(v)//unit)+'.'+str(abs(v)%unit).zfill(n)
    return '['+fmt(x[0]*unit//S)+', '+fmt(-((-x[1]*unit)//S))+']'


def shoot(label, b):
    state=(box(b),)*4+(box(0),)
    for _ in range(STEPS):
        state=step(state)
    p,q,h,k,j=state
    assert p[0]>0 and q[0]>0 and h[0]>0 and k[0]>0
    kp=sub(mul(add(p,q),k),q)
    print(label, 'b =', b)
    for name,val in zip(('P','Q','h','k','J','dk/dv'),(*state,kp)):
        print(' ',name,show(val))
    return p,q,h,k,j,kp


def main():
    lo=shoot('lower','0.73232280479010')
    hi=shoot('upper','0.73232280479013')
    assert lo[5][1] < 0 and hi[3][0] > S
    L=F(lo[4][0],S)
    U=F(hi[4][1]+hi[0][1],S)
    def contained(val,left,right):
        assert F(left) <= F(val[0],S) <= F(val[1],S) <= F(right)
    contained(lo[3],'0.99811','0.99812')
    contained(hi[3],'1.00240','1.00241')
    contained(lo[5],'-0.01332','-0.01331')
    contained(hi[5],'0.01700','0.01701')
    contained(lo[0],'8.862e-12','8.863e-12')
    contained(hi[0],'8.899e-12','8.900e-12')
    contained(lo[4],'0.64580128545848','0.64580128545849')
    contained(hi[4],'0.64580128545941','0.64580128545942')
    assert F('0.64580128545848')<L<U<F('0.64580128546832')
    assert F('0.79094181230')**2 < 3*L**2/2 < 3*U**2/2 < F('0.79094181232')**2
    print('J(infinity)',show((box(L)[0],box(U)[1]),14))
    left,right=F(2,9)/U**2, F(2,9)/L**2
    assert F('0.53283123540') < left < right < F('0.53283123543')
    assert F('2.13132494160') < 4*left < 4*right < F('2.13132494172')
    print('kappa',show((box(left)[0],box(right)[1]),14))
    print('4*kappa',show((box(4*left)[0],box(4*right)[1]),14))
    print('PASS')
if __name__=='__main__':
    main()
