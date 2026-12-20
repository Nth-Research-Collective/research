"""Exact trivariate certificates. Requires only the bundled dual_data.py and Python 3."""
from fractions import Fraction as F
from math import comb, lcm
from itertools import product
from pathlib import Path
import sys

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from dual_data import DUALS, FITS

def require(test,msg):
    if not test: raise ArithmeticError(msg)

class P(dict):
    """Trivariate Laurent polynomial."""
    def __add__(a,b):
        u=P(a)
        if not isinstance(b,P): b=P({(0,0,0):b})
        for m,x in b.items():
            if x:
                u[m]=u.get(m,0)+x
                if not u[m]: del u[m]
        return u
    __radd__=__add__
    def __neg__(a): return P({m:-x for m,x in a.items()})
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if not isinstance(b,P): return P({m:b*x for m,x in a.items() if x*b})
        u=P()
        for (i,j,k),x in a.items():
            for (s,t,v),y in b.items():
                m=(i+s,j+t,k+v)
                u[m]=u.get(m,0)+x*y
        return P({m:v for m,v in u.items() if v})
    __rmul__=__mul__
    def __pow__(a,k):
        if k<0:
            require(len(a)==1,'negative power of nonmonomial')
            (m,x),=a.items()
            return P({tuple(e*k for e in m): F(x)**k})
        u=P({(0,0,0):1})
        for _ in range(k): u=u*a
        return u

R=P({(1,0,0):1})
S=P({(0,1,0):1})
T=P({(0,0,1):1})
def aux(r):
    return [sum(F(c,10**30)*r**(i-10) for i,c in enumerate(row))-eps
            for row,eps in zip(FITS,[F(1,10**5),F(1,10**7)])]

def H(r):
    return F(86,100)**10*r**(-10)*(3-r)**12*F(1,2**12)
def lower_polys():
    # r^10 (K-P) and r^13 [H(K-0.56)-Q] for the two minorants.
    k=R**-3-F(384,1000)*(R**-1-F(1,8)*R**2)-F(34,100)
    for v,w in [(190,669),(317,217),(700,9)]:
        a=F(w,1000)
        for j in range(101):
            k-=a*R**(2*j)
            a*=-F(v*v,40000*(j+1)**2)
    p,q=aux(R)
    for f in [R**10*(k-p),R**13*(H(R)*(k-F(56,100))-q)]:
        require(min(i for i,j,t in f)>=0,'power')
        d=max(i for i,j,t in f)
        den=lcm(*(x.denominator for x in f.values()))
        a=[int(f.get((i,0,0),0)*den)*100**(d-i) for i in range(d+1)]
        b=[sum(a[j]*comb(j,i)*86**(j-i)*374**i for j in range(i,d+1)) for i in range(d+1)]
        h=lcm(*(comb(d,i) for i in range(d+1)))
        c=[b[i]*(h//comb(d,i)) for i in range(d+1)]
        z=[sum(comb(j,i)*c[i] for i in range(j+1)) for j in range(d+1)]
        print('Minorant degree and leaves:',d,positive_1d(z,0))

def positive_1d(a,depth):
    if min(a)>0: return 1
    require(depth<30 and a[0]>0 and a[-1]>0,'unverified minorant')
    left,right=[],[]
    for i in reversed(range(len(a))):
        left.append(a[0]<<i)
        right.append(a[-1]<<i)
        a=[x+y for x,y in zip(a,a[1:])]
    return positive_1d(left,depth+1)+positive_1d(right[::-1],depth+1)

def polynomial(n):
    data,directions=DUALS[n]
    c=[F(z,10**13) for z in data]
    require(min(c[0],c[1],c[11])>=0 and (n==8 or c[11]==0),'dual signs')
    r,s,t=R,S,T
    cost=F(2*n-3,comb(n,2))
    z=(s**2+t**2-r**2)*s**-1*t**-1*F(1,2)
    cheb=[P({(0,0,0):1}),z]
    for _ in range(5): cheb.append(2*z*cheb[-1]-cheb[-2])
    l2=2*r**-3-cost
    l4=12*r**-3-20*r**-6-(n-2)*(18*z**2-8)*s**-3*t**-3-cost
    diff=r**2-2*r**-1-F(n-2,2)*((r**2+s**2-t**2)*s**-3+(r**2+t**2-s**2)*t**-3)
    h=sum(x*r**e for x,e in zip(c[2:11],[1,0,-1,-2,-3,-4,-5,-6,-8]))
    p=c[0]*l2+c[1]*l4+h*diff
    if n==8: p+=c[11]*(aux(r)[1]+6*H(r)*(aux(s)[0]+aux(t)[0]))
    for j,coeff in directions:
        def f(a):return sum(F(x,10**13)*a**(1-i) for i,x in enumerate(coeff))
        p-=f(r)**2+(n-2)*f(s)*f(t)*cheb[j]
    q=p+P({(j,k,i):x for (i,j,k),x in p.items()})+P({(k,i,j):x for (i,j,k),x in p.items()})
    require(q==P({(i,k,j):x for (i,j,k),x in q.items()}),'symmetry')
    return (r*s*t)**10*q

def array(n):
    p=polynomial(n)
    d=22
    require(all(0<=min(m) and max(m)<=d for m in p),'degree')
    den=lcm(*(x.denominator for x in p.values()))
    a=[int(p.get(m,0)*den) for m in product(range(d+1),repeat=3)]
    L=86 if n==8 else 100
    U=460
    scale=lcm(*(comb(d,i) for i in range(d+1)))
    C=[[100**(d-j)*sum(comb(j,k)*L**(j-k)*(U-L)**k*comb(i,k)*(scale//comb(d,k)) for k in range(min(i,j)+1))for j in range(d+1)]for i in range(d+1)]
    stride=(d+1)**2
    for _ in range(3):
        a=[sum(x*y for x,y in zip(row,a[b::stride])) for b in range(stride) for row in C]
    return a,d,L,U

def split(a,d):
    # Split along the first coordinate. Left-rotate the coordinate ordering.
    count=(d+1)**2
    left=[]; right=[]
    for j in range(count):
        v=a[j::count]
        w=[]
        for i in range(d,-1,-1):
            left.append(v[0]<<i)
            w.append(v[-1]<<i)
            v=[x+y for x,y in zip(v,v[1:])]
        right.extend(reversed(w))
    return left,right

def clipped(a,q,d,rank):
    # Search for a nonnegative multiplier of the triangle inequality.
    i=rank%3
    e=[1,1,-1]
    h=[[sign*(l*d+(r-l)*j) for j in range(d+1)]
       for (l,r),sign in zip(q,e)]
    h=h[i:]+h[:i]
    A,B,C=h
    # First infer the necessary lower bounds. Indices are row-major.
    num,den=0,1
    for index,x in enumerate(a):
        if x>0: continue
        v,k=divmod(index,d+1)
        i,j=divmod(v,d+1)
        v=A[i]+B[j]+C[k]
        if v>=0:return False
        if -x*den>=num*(-v): num,den=-x,-v
    idx=0
    for r in A:
        for s in B:
            rs=r+s
            for t in C:
                y=rs+t
                if y>=0 and a[idx]*den<=num*y:return False
                idx+=1
    return True

def check(a,d,L,U):
    nodes=[0]*50
    def visit(a,q,rank):
        nodes[rank]+=1
        if min(a)>0:return
        if clipped(a,q,d,rank):return
        require(rank<42,('unresolved',q))
        i=rank%3
        l,r=q[i]
        m=(l+r)//2
        for child,pair in zip(split(a,d),[(l,m),(m,r)]):
            z=list(q);z[i]=pair
            if z[0][0]>z[1][1] or z[1][0]>z[2][1] or z[0][1]+z[1][1]<z[2][0]:continue
            visit(child,z,rank+1)
    visit(a,[(L<<15,U<<15)]*3,0)
    print('Nodes and depth',sum(nodes),max(i for i,x in enumerate(nodes) if x))
if __name__=='__main__':
    lower_polys()
    for n in [8,9]:
        print('Testing n =',n,flush=True)
        check(*array(n))
