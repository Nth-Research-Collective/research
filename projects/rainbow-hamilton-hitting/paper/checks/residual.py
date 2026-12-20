#!/usr/bin/env python3
"""Check the full remaining support after using a path with a reversed arc."""
from itertools import combinations, product, permutations
from math import comb, factorial
from collections import Counter

# n=4, q=5, h=1. The candidate center sites are vertex 0 and color 4.
# On all valid records the two nonloop arrivals incident to 0 are 1->0
# and 2->0. The latter can be late. Color 4 is absent. The proxy takes
# the first time after (or at) the early cutoff with both arrivals.
# Force 1->0->2 with colors 0,1. A point at head 2 need not meet 0.
vertices=tuple(range(4))
colors=tuple(range(5))
forced=((1,0,0),(2,0,1))
surv=((2,3),(1,3),(2,3))
pool=tuple(product(*surv))
coords=tuple((i,v) for i in range(3) for v in surv[i])
removed=tuple((i,v) for i,vs in enumerate((vertices,vertices,colors))
              for v in vs if v not in surv[i] and v not in (0 if i<2 else 4,))
extra=tuple(e for e in product(vertices[1:],vertices[1:],colors[:4])
            if e not in pool)
assert len(pool)==8 and len(extra)==28

def subs(xs,j):
    return (v for i in range(j+1) for v in combinations(xs,i))

def centers(points):
    verts=set(vertices)-{e[0] for e in points}
    verts |= set(vertices)-{e[1] for e in points}
    cols=set(colors)-{e[2] for e in points}
    return verts,cols

def counts(points):
    return Counter((i,e[i]) for e in points for i in range(3))

def check_cycles(R):
    # J identifies path-start head 1 with path-end tail 2, and 3 with 3.
    # The two-block permutation must transpose 2,3.
    proj=sum(all({e[i] for e in A}==set(surv[i]) for i in range(3))
             and all({1:2,3:3}[j]!=i for i,j,c in A) for A in combinations(R,2))
    # Compare to direct completion of 1->0->2 on the original labels.
    direct=sum((2,3,c) in R and (3,1,d) in R for c,d in permutations((2,3)))
    assert proj==direct
    return proj

def residual():
    for late in (False,True):
        valid=multiple=records=nonconstant=loops=completions=0
        for other in subs(extra,2):
            # This record reveals all cells outside the 2x2x2 residual
            # product including all zeros. The two incoming points and
            # the color-4 stream are exactly the center exposure.
            early=forced[:2-int(late)]+other
            b=counts(early)
            settled=all(b[v]>=1 for v in removed)
            h={v:1-b[v] for v in coords}
            A=Counter()
            B=Counter()
            for R in subs(pool,len(pool)):
                # Direct original-orientation center tests, versus just
                # the settled removed coordinates and the residual floors.
                ok=centers(early+R)==({0},{4})
                cr=counts(R)
                pred=settled and all(cr[v]>=h[v] for v in coords)
                assert ok==pred
                if ok:
                    # M distinct Poisson points, equal rates. Under
                    # indexing by ordered draws each support has M! orders.
                    A[len(R)]+=1
                    B[len(R)]+=factorial(len(R))
                    valid+=1
                    loops+=int(any(i==j for i,j,c in R))
                    completions+=check_cycles(R)
            if A:
                nonconstant+=int(h[(1,1)]!=h[(1,3)])
            for m,r in A.items():
                assert B[m]==factorial(m)*r
                records+=1
                multiple+=int(r>1)
        print("late=%s viable records=%d nonsingleton=%d unequal-head exposures=%d"
              % (late,records,multiple,nonconstant))
        print("  candidate supports=%d valid=%d with loops=%d cycles=%d"
              % (sum(comb(len(extra),j) for j in range(3))*256,valid,loops,completions))
        assert min(valid,multiple,loops,nonconstant,completions)>0

def orientations():
    # Every edge of K4 plus one parallel copy. Test all traversal
    # disagreement budgets by direct enumeration of orientation vectors.
    data=tuple((i,j,c) for c,(i,j) in enumerate(combinations(vertices,2)))+((0,1,2),)
    traversals=[]
    for perm in permutations((1,2,3)):
        order=(0,)+perm+(0,)
        pools=[[k for k,(a,b,c) in enumerate(data) if {a,b}=={i,j}]
               for i,j in zip(order,order[1:])]
        for e in product(*pools):
            if len({data[k][2] for k in e})==4:
                traversals.append(tuple((k,data[k][0]!=order[t]) for t,k in enumerate(e)))
    X=len(traversals)//2
    assert X>3
    for b in range(5):
        lhs=sum(sum(coins[k]!=direction for k,direction in t)<=b
                for coins in product((0,1),repeat=len(data)) for t in traversals)
        rhs=2*X*2**(len(data)-4)*sum(comb(4,j) for j in range(b+1))
        assert lhs==rhs
    print("orientation identity: X=%d orientations=%d budgets=5"%(X,2**len(data)))

if __name__=='__main__':
    residual()
    orientations()
    print("residual and traversal checks passed")
