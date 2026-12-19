"""Exact uniform tree weights, normalization, and tie flux on small instances.

Uses rational potentials.  It computes conditional tie weights by integrating
piecewise polynomials, lists every labelled tree via Prüfer codes, and checks
the disjoint path and rooted-forest formula by principal determinants.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd
from functools import reduce

stats = Counter()


def weight(d, j, k):
    """Integral of product of linear survival probabilities, excluding j,k."""
    stop = 1+min(d[j], d[k])
    start = max(d[j], d[k])
    pts = sorted({start, stop} |
                 {x+r for x in d for r in (0, 1) if start < x+r < stop})
    ans = F(0)
    for a, b in zip(pts, pts[1:]):
        coeff = [F(1)]
        for l,x in enumerate(d):
            if l in (j,k) or x>=b:
                continue
            if x+1<=a:
                coeff = []
                break
            coeff = [(1+x)*f-g for f,g in zip(coeff+[0], [0]+coeff)]
        ans += sum(z*(b**(h+1)-a**(h+1))/(h+1) for h,z in enumerate(coeff))
    assert 0 < ans <= 1
    stats['weights']+=1
    return ans


def det(A):
    n=len(A)
    if n==0:
        return 1
    # All principal minors here are nonsingular except the full Laplacian.
    A=[list(row) for row in A]
    denominator=1
    for k in range(n-1):
        pivot=A[k][k]
        assert pivot!=0
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j],rem=divmod(pivot*A[i][j]-A[i][k]*A[k][j],denominator)
                assert rem==0
        denominator=pivot
    return A[-1][-1]


def tree(code,n):
    deg=[1]*n
    for i in code:
        deg[i]+=1
    for i in code:
        v=deg.index(1)
        yield v,i
        deg[v]-=1
        deg[i]-=1
    yield tuple(i for i in range(n) if deg[i])


def check(d):
    n=len(d)
    V=tuple(range(n))
    w0={(i,j):weight(d,i,j) for i,j in combinations(V,2)}
    def lcm(a,b): return a*b//gcd(a,b)
    scale=reduce(lcm,[x.denominator for x in w0.values()])
    w=[[0]*n for i in V]
    for (i,j),x in w0.items():
        w[i][j]=w[j][i]=int(x*scale)
    L=[[sum(w[i]) if j==i else -w[i][j] for j in V] for i in V]
    totals=Counter()
    Q=0
    for code in product(V, repeat=n-2):
        graph=[[] for i in V]
        wt=1
        for v,i in tree(code,n):
            graph[v].append(i)
            graph[i].append(v)
            wt*=w[v][i]
        Q+=wt
        for i in V:
            todo=[(i,-1,1)]
            while todo:
                j,prev,l=todo.pop()
                if i!=j:
                    totals[l]+=wt*w[i][j]
                todo.extend((k,j,l+1) for k in graph[j] if k!=prev)
        stats['trees']+=1
    minors={}
    for l in range(1,n+1):
        for path in combinations(V,l):
            outside=tuple(v for v in V if v not in path)
            minors[path]=det([[L[i][j] for j in outside] for i in outside])
            if l==1:
                assert minors[path]==Q
            stats['minors']+=1
    assert sum(totals.values())==sum(map(sum,w))*Q
    for l in range(2,n+1):
        total=0
        for p in permutations(V,l):
            wt=1
            for x,y in zip(p,p[1:]+p[:1]):
                wt*=w[x][y]
            total+=wt*minors[tuple(sorted(p))]
            stats['closed_walks']+=1
        assert total==totals[l]
        stats['length_classes']+=1


def cut_test(n):
    # Test uniform support averaging and two different joint price rules.
    V=tuple(range(n))
    sets=[frozenset([i,(i+1)%n]) for i in V]
    demand=[i%3+1 for i in V]
    for l in range(2,n+1):
        count=Counter()
        for p in permutations(V,l):
            support=frozenset(p)
            sigma=dict(zip(p,p[1:]+p[:1]))
            hit=[y for S,y in zip(sets,demand)
                 if {sigma.get(i,i) for i in S}!=S]
            assert hit==[y for S,y in zip(sets,demand)
                         if S & support and support-S]
            assert sum(hit)>=max(hit,default=0)
            count[support]+=1
            stats['cut_cycles']+=1
        assert len(set(count.values()))==1


if __name__=='__main__':
    for n in range(2,7):
        check([F(i,2*n) for i in range(n)])
        check([F(i*i,n*n) for i in range(n)])
    for n in range(4,8):
        cut_test(n)
    print('PASS uniform hazard', ' '.join(f'{key}={value}' for key,value in sorted(stats.items())))
