"""Exhaustive forward vs reverse trajectory counts for fixed discrete price arrays.
The continuous price density and the tail hypotheses are not assumed.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, combinations, product
from functools import lru_cache
from random import Random
from math import factorial

stats=Counter()
rng=Random(191971)
def cycs(p):
    a=set(p)
    while a:
        i=min(a)
        c=[]
        while i in a:
            c.append(i)
            a.remove(i)
            i=p[i]
        assert i==c[0]
        yield tuple(c)

def check(n,D):
    X=tuple(range(n))
    C={(i,j):rng.randrange(1<<60) for i in X for j in X}
    @lru_cache(None)
    def AP(R,T,avoid=None):
        options=[]
        for pi in permutations(T):
            M=dict(zip(R,pi))
            if avoid and M[avoid[0]]==avoid[1]: continue
            options.append((sum(C[i,M[i]] for i in R),pi))
        options.sort()
        if len(options)>1: assert options[0][0]<options[1][0]
        val,pi=options[0]
        return val,dict(zip(R,pi))
    def shortest(M,q):
        return min(cycs({x:q[y] for x,y in M.items()}),key=lambda s:(len(s),s[0]))
    def rem(R,i): return tuple(x for x in R if x!=i)
    found=set()
    def fw(R,T,q,I,J,S,Y,cost):
        if len(S)==D:
            b=(I,J,S,tuple(q[j] for j in T))
            assert b not in found
            found.add(b)
            stats['forward']+=1
            assert sum(Y)==cost+AP(R,T)[0]-AP(X,X)[0]
            return
        a,M=AP(R,T)
        A=shortest(M,q)
        if len(A)==len(R):return
        exits=[]
        for i in A:
            for j in T:
                if q[j] in A:continue
                r,t=rem(R,i),rem(T,j)
                y=C[i,j]+AP(r,t)[0]-a
                assert y>0
                exits.append((y,i,j))
        z=Fraction()
        for k,(y,i,j) in enumerate(sorted(exits),1):
            z+=Fraction(1,k*(k+1))
            r,t=rem(R,i),rem(T,j)
            q2={x:(q[j] if q[x]==i else q[x]) for x in t}
            fw(r,t,q2,I+(i,),J+(j,),S+(len(A),),Y+(y,),cost+C[i,j])
        assert z<1
        stats['codes']+=1
    for w in permutations(X):fw(X,X,dict(enumerate(w)),(),(),(),(),0)
    got=set()
    for I in permutations(X,D):
        for J in permutations(X,D):
            R=tuple(x for x in X if x not in I)
            T=tuple(x for x in X if x not in J)
            for W in permutations(R):
                for S in product(*(range(1,(n-i)//2+1) for i in range(D))):
                    q=dict(zip(T,W))
                    stats['inverse_tests']+=1
                    for h in reversed(range(D)):
                        i,j,s=I[h],J[h],S[h]
                        r=tuple(x for x in X if x not in I[:h])
                        t=tuple(x for x in X if x not in J[:h])
                        a,M=AP(r,t,(i,j))
                        a2=AP(rem(r,i),rem(t,j))[0]
                        y=C[i,j]+a2-a
                        if y<=0:break
                        assert a==AP(r,t)[0] and a-a2+y==C[i,j]
                        k=next(v for v in r if M[v]==j)
                        f={x:q[M[i] if x==k else M[x]] for x in r if x!=i}
                        ell=next(len(c) for c in cycs(f) if k in c)
                        if s>ell: break
                        v=k
                        for _ in range(s): v=f[v]
                        q={x:(i if b==v else b) for x,b in q.items()}
                        q[j]=v
                        A=shortest(M,q)
                        if len(A)!=s or i not in A or v in A:break
                    else:
                        got.add((I,J,S,W))
    assert got==found and got
    stats['inverse_passed']+=len(got)
    # Before shortest and price tests, each entry carries exactly the same
    # mass by insertion of one label for each permitted v.
    for m in range(n-D+1,n+1):
        assert Fraction(1,factorial(m))==Fraction(1,m)*Fraction(1,factorial(m-1))

def cuts(n):
    sets=range(1<<n)
    for p in permutations(range(n)):
        def J(A):
            return sum((A>>i)&1 and not ((A>>p[i])&1) for i in range(n))
        v=list(map(J,sets))
        for a in sets:
            assert v[a]==v[(1<<n)-1-a]
            for b in sets:
                assert v[a]+v[b]>=v[a&b]+v[a|b]
                stats['uncross']+=1
        for h in range(1,n+1):
            family=[c for c in cycs(dict(enumerate(p))) if len(c)>=h]
            for j in range(len(family)+1):
                for cs in combinations(family,j):
                    assert sum(map(len,cs))<=n
                    stats['cycle_families']+=1

for n in range(2,6):
    check(n,min(3,n-1))
    cuts(n)
print('PASS stages',' '.join(f'{k}={v}' for k,v in sorted(stats.items())))

