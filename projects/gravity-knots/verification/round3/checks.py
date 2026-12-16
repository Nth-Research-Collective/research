#!/usr/bin/env python3
"""Reproducible rational interval enclosures and exact polynomial checks."""
from math import comb, isqrt
from fractions import Fraction as Q
import sympy as sp
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
print("Python",sys.version.split()[0],"SymPy",sp.__version__)

def show(lo,hi,places=16):
    scale=10**places
    def out(n):
        return f"{n//scale}.{n%scale:0{places}d}"
    assert 0<=lo<=hi
    l=(lo*scale)//1
    u=-((-hi*scale)//1)
    assert Q(l,scale)<=lo<=hi<=Q(u,scale)
    return "["+out(l)+", "+out(u)+"]"

def moment(j,p,n=256):
    """Average of (1-e cos u)^(1-p) in eccentric anomaly.
    All arithmetic is rational, including the majorant for the remainder."""
    j,p=Q(j),Q(p)
    assert 0<j<=1 and 1<=p<=3
    a=p-1
    e2=1-j*j
    # term k is (a)_(2k) e^(2k) / (4^k (k!)^2)
    def ratio(k):
        return (a+2*k)*(a+2*k+1)*e2/(4*(k+1)**2)
    term=Q(1)
    total=Q(0)
    for k in range(n):
        if p==Q(3,2):
            assert term == Q(comb(4*k,2*k)*comb(2*k,k),64**k)*e2**k
        total+=term
        term*=ratio(k)
    R=e2*(1+Q(1,2*(n+1)))
    assert 0<=ratio(n)<=R<1
    return total,total+term/(1-R)

j=Q(3,5)
for p in [1,Q(3,2),2,Q(5,2),Q(11,4),3]:
    l,u=moment(j,p)
    assert u-l<Q(1,10**45)
    if p in (1,2,3):
        exact={1:Q(1),2:1/j,3:1/j**3}[p]
        assert l<=exact<=u
    print("M",p,"at j=3/5",show(l,u))
# p=4 and c^2=25/18. M4(j)=(3-j^2)/(2j^5).
c2=Q(25,18)
cmin=Q(isqrt((c2*10**60)//1),10**30)
cmax=cmin+Q(1,10**30)
assert cmin*cmin<=c2<cmax*cmax
ratio=(3-j*j/c2)/(3-j*j)
assert cmin*ratio>1
print("Euler/Lagrange moment ratio, p=4 j=3/5",show(cmin*ratio,cmax*ratio))
# Fixed rational p-coefficients with y^p and r^p as formal differential variables.
y,Z,p,r,b,M=sp.symbols("y Z p r b M")
A,B=5-2*p,2*p-1
F=A*b+B*r**2-M*Z*(5*b-r**2)
def D(expr,var):
    return sp.diff(expr,var)+p*Z/var*sp.diff(expr,Z)
def zero(expr):
    assert sp.cancel(expr)==0,expr
zero(D(Z*(5-y*y)/(A+B*y*y),y)-Z/y*(1-y*y)*(5*p*A+p*B*y*y)/(A+B*y*y)**2)
h0=-2*r**2*(1/Z-M)/(r*r-b)
zero((5-2*p)*r/Z-5*M*r+2*r*h0+r/Z*F/(r*r-b))
F0=F.subs(b,r*(2-r))
he=r*(1/Z-M)/(1-r)
hre=(he-M-(p-1)/Z)/(3*(1-r))
zero(3*(1-r)**2*Z/r*(he+2*r*hre)-F0/(2*r))
zero(Z*(1-r)*(-he-(sp.Rational(5,2)-p)/Z+5*M/2)+F0/(4*r))
assert Q(25,24)**3<Q(20,8)**2
assert Q(8,256)*2*Q(4,3)**7<1 and Q(2,256)*Q(4,3)**8<Q(1,3)
print("Multiplier derivative, interior zero, both seam identities, loss and Picard checks passed.")
# Polynomial equations. Mass constants are independent symbols for conservative bounds.
def vec(st):
    return sp.Matrix(sp.symbols(st+'0:3'))
x,u,a,W,V=map(vec,['x','u','a','W','V'])
s,p,h,t=sp.symbols('s p h t')
m,m3,c1,c2,g1,g2=sp.symbols('m m3 c1 c2 g1 g2')
b1,b2=sp.symbols('b1 b2')
q1,q2=vec('qp'),vec('qm')
def outer(b,q,c):
    d=s*V+c*u
    db=-b*q.dot(d)
    dq=b*b*d-2*q*q.dot(d)
    df=b**3*d-3*b*q*q.dot(d)
    for w in db*q+b*dq-df:
        zero(w)
    return db,dq,df
bp,qp,fp=outer(b1,q1,c1)
bm,qm,fm=outer(b2,q2,c2)
F=m3*(b2*q2-b1*q1)
Fp=m3*(fm-fp)
dp=2*h*s+m+s*x.dot(F)
da=(2*h+x.dot(F))*u+3*s*p*F+s*s*Fp
dV=-s*(g1*b1*q1+g2*b2*q2)
Y=[*x,s,*u,p,h,*a,*W,*V,b1,*q1,b2,*q2,t]
P=[*u,p,*a,dp,u.dot(F),*da,*(s*V),*dV,bp,*qp,bm,*qm,s]
assert len(Y)==len(P)==len(set(Y))==27
# Check by differentiating acceleration and binary energy on the physical locus.
v=vec('v')
vp=-m*x/s**2+s*F
for w in (dp*v+p*vp-m*(v-x*p/s**2)+2*s*p*F+s*s*Fp-da).subs(dict(zip(u,s*v))):
    zero(w)
zero((v.dot(vp)+m*p/s**2-s*v.dot(F)).subs(p,x.dot(v)))
zero((s*v.dot(v)+x.dot(vp)-dp.subs(h,v.dot(v)/2-m/s)).expand().subs(x[2]**2,s**2-x[0]**2-x[1]**2))
# l1 includes mass symbols, but degree counts only state variables.
def size(w):
    pol=sp.Poly(w,*Y,m,m3,c1,c2,g1,g2)
    return max(sum(ex[:len(Y)]) for ex in pol.monoms()),sum(map(abs,pol.coeffs()))
sizes=[size(w) for w in P]
print("State degrees and coefficient sums",sizes)
assert all(d<=7 and z<=128 for d,z in sizes)
print("27 components, maximum degree",max(d for d,z in sizes),"maximum l1",max(z for d,z in sizes))
mu=Q(1,3)
H=256/mu**2
K=2**18*H**6
assert 128*H**6/K<=Q(1,256)
assert 16*H/K<=mu**4/4096
print("Equal mass constants H",H,"K",K,"B_star",2**50*H**10)
# Check the frozen quadrature and flux polynomials on both sides of the breakpoint.
L,Dd,z=sp.symbols("L D z", positive=True)
low=z*(Dd-z)*(L**2-z**2/3)
high=2*L**3*(Dd-z)/3
zero(sp.integrate(low,(z,0,Dd))-(L**2*Dd**3/6-Dd**5/60))
zero(sp.integrate(low,(z,0,L))+sp.integrate(high,(z,L,Dd))-
     (L**3*Dd**2/3-L**4*Dd/4+L**5/15))
zero(sp.integrate(z*(Dd-z)/L,(z,0,Dd))-Dd**3/(6*L))
zero(sp.integrate(z*(Dd-z)/L,(z,0,L))+sp.integrate(Dd-z,(z,L,Dd))-
     (Dd**2/2-L*Dd/2+L**2/6))
print("All four flux polynomials checked.")

lam=4096/mu**5
eps=mu**4/4096
a=mu**2/2
eta=lam**-18
delta=1/(2*K)
assert lam>10**4 and 324/mu+2<lam
assert mu**2/(324/mu+2)>=1/lam
assert (4*lam**-6)**2/mu <= (1/(20*lam))**2
assert mu/(2*lam**3)>=lam**-5
assert 2*lam**5+2*lam**16+(1+2*lam**11)**2/(2*mu**3)<lam**40
assert a/2-eta*lam**14>=eta/2
assert 256*lam/a**2 <= lam**6
assert (eta/4)**2/lam**41>=lam**-80
assert 24*H*delta<1 and 24*H*delta**2<1
assert mu**3/(6*eps)>324/mu+4
def rootbounds(x):
    scale=10**40
    u=Q(isqrt((x*scale**2)//1),scale)
    v=u+1/Q(scale)
    assert u*u<=x<v*v
    return u,v
ulo,uhi=rootbounds(2/mu**3)
mlo,mhi=rootbounds(mu)
clo,chi=3*ulo*lam**44,3*uhi*lam**44
def numerator(cs,rt,uu):
    return 6*cs/(eps*rt)+22*8*K*(uu+1)/mu**2
blo=numerator(clo,mhi,ulo)/Q(31415926536,10**10)
bhi=numerator(chi,mlo,uhi)/Q(31415926535,10**10)
for name,l,u in (("C_S",clo,chi),("C_B",blo,bhi)):
    e=len(str(l//1))-1
    print("Equal masses",name,show(l/10**e,u/10**e,8),"times 10^",e)
print("Section 8 constants checked. All checks passed.")
