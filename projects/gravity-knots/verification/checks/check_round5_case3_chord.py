#!/usr/bin/env python3
"""Check section isolation and the swept chord on the enclosed case-3 flight."""

from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
import sys

from check_round5_knot_flux import diagram

D=10**9
YERR,YVERR=650,500
BERR=800
ENTER=(133,134)
EXIT=(3863,3864)


def determinant(mat):
    """Bareiss determinant, with exact pivoting."""
    a=[row[:] for row in mat]
    sign,old=1,1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if i!=j:
            a[j],a[i]=a[i],a[j]
            sign=-sign
        p=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k],r=divmod(a[j][k]*p-a[j][i]*a[i][k],old)
                assert not r
            a[j][i]=0
        old=p
    return sign*a[-1][-1]


def knot_det(poly):
    from bisect import bisect_left
    cuts=diagram(poly,lambda p:(11*p[0]+2*p[1]+p[2],13*p[1]-3*p[2],p[2]))
    n=len(cuts)
    assert n>=2
    ends=[u for u,_ in cuts]
    rows=[[0]*n for _ in ends]
    for i,(_,over) in enumerate(cuts):
        rows[i][i]+=1
        rows[i][(i+1)%n]+=1
        rows[i][bisect_left(ends,over)%n]-=2
    return n,abs(determinant([row[:-1] for row in rows[:-1]]))


def verify(nodes,ops_path):
    assert sha256(ops_path.read_bytes()).hexdigest()=='7d273284ce22431270afbae55275ee9453ea0728311c0896f82318ab5b6d6779'
    spec=spec_from_file_location('round5_exact_geometry',ops_path)
    g=module_from_spec(spec)
    spec.loader.exec_module(g)
    low,up=g.lower,g.length
    dot,sub,mul,cross=g.dot,g.sub,g.mul,g.cross
    rows=[list(map(int,line.split())) for line in nodes.read_text().splitlines()]
    assert len(rows)==3865 and all(len(q)==9 for q in rows)
    P,Y,YV=[[tuple(row[k:k+3]) for row in rows] for k in (0,3,6)]
    assert YERR**2>3*350**2 and YVERR**2>3*250**2 and BERR**2>3*440**2
    assert 36*Q(29,100)**2>3 and 24*Q(29,100)**2>2
    # The global certified separation and energy give these crude bounds.
    assert 6*6 > 3*(3/Q(29,100)-1)
    # Radius monotonicity across both hit windows, by the nearest node.
    # d(y.V)/dt = |V|^2 + y.A, with |y| < 10 and |A| <=36.
    y_interp=YERR+(Q(36*D,8*128**2)).__ceil__()
    assert max(map(up,Y))+y_interp<10*D
    d_margin=Q((36+10*36)*D*D,256)
    def dot_error(j):
        return YERR*up(YV[j])+YVERR*up(Y[j])+YERR*YVERR
    left_end,right_start=146,3849
    for j in range(left_end+1):
        assert dot(Y[j],YV[j])+dot_error(j)+d_margin<0,('inward derivative',j)
    for j in range(right_start,3865):
        assert dot(Y[j],YV[j])-dot_error(j)-d_margin>0,('outward derivative',j)
    for j in range(left_end,right_start+1):
        assert up(Y[j])+y_interp<8*D,('middle radius',j)
    for j,k,d in ((*ENTER,-1),(*EXIT,1)):
        if d==-1:
            assert low(Y[j])-YERR>8*D and up(Y[k])+YERR<8*D
        else:
            assert up(Y[j])+YERR<8*D and low(Y[k])-YERR>8*D
    # On this interval other Jacobi radii are <=|y|/2+3|x|/4 < 8.
    assert Q(10,2)+Q(3,4)*Q(123,100)<8
    print('Exactly two transverse radius-eight hits: node brackets', ENTER, EXIT)

    P=P[ENTER[0]:EXIT[1]+1]
    n=len(P)-1
    G=BERR+Q(24*D,8*128**2).__ceil__()
    V=2*128*BERR+24*D//256
    U=[mul(sub(b,a),128) for a,b in zip(P,P[1:])]
    assert all(low(u)>V for u in U),'slow polygon segment'
    monotone=sep=0
    for i,j in g.pairs([g.rect(a,b,G) for a,b in zip(P,P[1:])]):
        m=U[(i+j)//2]
        if j-i<=64 and all(dot(m,U[k])>up(m)*V for k in range(i,j+1)):
            monotone+=1
        else:
            assert not g.overlap(P,i,j,G),('arc pair',i,j)
            sep+=1
    A=(P[0],P[1]); B=(P[-2],P[-1]); hull=A+B
    w=sub(B[0],A[1])
    assert low(w)>up(sub(A[0],A[1]))+up(sub(B[0],B[1]))+2*G

    def check_join(indices):
        indices=list(indices)
        v=U[indices[0]]
        for k in (1,2,5,10,20,50,100,200):
            m=sub(mul(cross(w,cross(v,w)),k),mul(w,dot(w,w)))
            if any(dot(m,sub(a,b))<=2*G*up(m) for a in A for b in B):
                continue
            count=0
            for i in indices:
                if dot(m,U[i])<=up(m)*V:
                    break
                count+=1
            if count>=2:
                return count
        raise AssertionError('uncertified join')

    left,right=check_join(range(n)),check_join(range(n-1,-1,-1))
    for i in range(left,n-right):
        a,b=P[i:i+2]
        u=sub(b,a)
        axes=[u]+[cross(sub(q,p),sub(r,p)) for p,q,r in combinations(hull,3)]
        for p,q in combinations(hull,2):
            v=sub(q,p)
            axes.extend([v,cross(v,u),cross(v,cross(sub(p,a),v)),
                         cross(v,cross(sub(p,b),v)),sub(a,p),sub(b,p),cross(u,cross(sub(p,a),u))])
        for m in axes:
            lo,hi=sorted((dot(m,a),dot(m,b)))
            low,high=min(dot(m,p) for p in hull),max(dot(m,p) for p in hull)
            if max(lo-high,low-hi)>2*G*up(m):
                break
        else:
            raise AssertionError(('swept chord',i+ENTER[0]))
    print('Arc pairs:',monotone,'monotone,',sep,'extra separators')
    print('Joining height ranges',left,right,'middle separators',n-left-right)
    d=knot_det(P[1:-1])
    assert d[1]==5
    print('PASS full chord isotopy; projected crossings',d[0],'knot determinant',d[1])


if __name__=='__main__':
    verify(Path(sys.argv[1]),Path(sys.argv[2])/'knot.py')
