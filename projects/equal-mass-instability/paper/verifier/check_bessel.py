"""Exact Bernstein certificate for three Bessel bounds. Python 3 standard library."""
from math import factorial,comb,lcm
from fractions import Fraction as F

# lambda, beta and c are in thousandths. Frequencies are in hundredths.
DATA={
    10:(381,290,[(180,641),(300,232)]),
    9:(381,315,[(180,345),(190,307),(300,39),(310,182),(680,12)]),
    8:(384,340,[(190,669),(317,217),(700,9)]),
}
N=100
D=2*N+3
CHOOSE=[[comb(i,j) for j in range(i+1)] for i in range(D+1)]

def check(ok,reason):
    if not ok:
        raise ArithmeticError(reason)

def polynomial(s,extra):
    # Lower polynomial for r^3 (K(r)-extra) on [0,8].
    lam,beta,terms=DATA[s]
    c=[F(0)]*(D+1)
    c[0]=F(1)
    c[2]=-F(lam,1000)
    c[3]=-F(beta,1000)-extra
    c[5]=F(lam,1000*s)
    for k,w in terms:
        a=F(w,1000)
        for j in range(N+1):
            c[2*j+3]-=a
            a*=-F(k*k,40000*(j+1)**2)
        check(8*k<=200*(N+1),'alternating tail')
    den=lcm(*(x.denominator for x in c))
    return [int(den*x) for x in c]

def bernstein(c,L,R):
    # Power basis on r=(L+(R-L)x)/100, scaled by 100^D
    powers=[0]*(D+1)
    for h,v in enumerate(c):
        if v:
            z=v*100**(D-h)
            for i in range(h+1):
                powers[i]+=z*CHOOSE[h][i]*L**(h-i)*(R-L)**i
    # Bernstein basis of degree D, extra scale D!
    a=[x*factorial(i)*factorial(D-i) for i,x in enumerate(powers)]
    return [sum(w*y for w,y in zip(a,row)) for row in CHOOSE]

def check_positive(b,depth=0):
    if min(b)>0:
        return 1,depth
    check(depth<20 and b[0]>0 and b[-1]>0,('nonpositive or unresolved',depth))
    # de Casteljau at the midpoint. Each child has an extra scale 2^D.
    left=[]
    right=[]
    cur=b
    for j in range(D+1):
        left.append(cur[0]<<(D-j))
        right.append(cur[-1]<<(D-j))
        cur=[x+y for x,y in zip(cur,cur[1:])]
    l,dl=check_positive(left,depth+1)
    r,dr=check_positive(right[::-1],depth+1)
    return l+r,max(dl,dr)

def main():
    for s,(lam,beta,terms) in DATA.items():
        mass=F(sum(w for k,w in terms),1000)
        budget=F(2*s-3,2)-F(beta*s*(s-1),2000)+s*mass/2
        check(budget=={10:-F(185,1000),9:F(1425,10000),8:F(56,100)}[s],'budget')
        if s==10:
            check(F(1,s)-F(beta,2000)<0,'large n')
        check(F(lam,1000)*(F(64,s)-F(1,8))-F(beta,1000)-mass>max(0,budget),'tail')
        cases=[(0,800,F(0))]
        if s<10:
            cases.extend([(0,86 if s==8 else 100,budget),(460,800,budget)])
        for l,r,h in cases:
            b=bernstein(polynomial(s,h),l,r)
            print('s, interval (hundredths), lower bound, (leaves, depth):',
                  s,(l,r),h,check_positive(b))
    print('All Bessel inequalities passed.')
if __name__=='__main__':
    main()
