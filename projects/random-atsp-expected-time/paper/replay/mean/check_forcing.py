"""Finite exact checks of forced tour histories. No asymptotic test."""
from fractions import Fraction
from itertools import permutations
from math import factorial
import random

rng = random.Random(20261218)
counts = dict(matrices=0, prefixes=0, histories=0, restored=0, max_depth=0)
def test(n):
    V = tuple(range(n))
    x = {(a,b):rng.randrange(1,2**56) for a in V for b in V if a!=b}
    def tour(p):
        q=(0,)+p
        return frozenset(zip(q,q[1:]+(0,)))
    tours = [tour(p) for p in permutations(V[1:])]
    def total(T):
        return sum(x[e] for e in T)
    costs={T:total(T) for T in tours}
    assert len(set(costs.values())) == len(tours)
    tours.sort(key=costs.get)
    Z = costs[tours[0]]
    def winner(D):
        return next(T for T in tours if D<=T)
    counts['matrices']+=1
    seen=set()
    def row_and_bound(P):
        succ=dict(P)
        heads=tuple(i for i in V if i not in succ.values())
        def last(i):
            while i in succ:
                i=succ[i]
            return i
        tails=tuple(map(last,heads))
        m=len(heads)
        ap=[]
        for p in permutations(range(m)):
            if all(i!=v for i,v in enumerate(p)):
                cost=sum(x[tails[i],heads[v]] for i,v in enumerate(p))
                ap.append((cost,p))
        base,opt=min(ap)
        rest=set(range(m))
        cycles=[]
        while rest:
            u=min(rest)
            c=[]
            while u in rest:
                rest.remove(u)
                c.append(tails[u])
                u=opt[u]
            cycles.append((len(c),min(c)))
        row=min(cycles)[1] if len(cycles)>1 else min(tails)
        b={(i,j):min(c for c,p in ap if p[i]==j)
             for i in range(m) for j in range(m) if i!=j}
        lower=max(min(c for (i,j),c in b.items()
                      if (mask>>i)&1 and not (mask>>j)&1)
                  for mask in range(1,2**m-1))
        assert base<=lower<=costs[winner(P)]-total(P)
        return row,lower
    def visit(P):
        counts['prefixes']+=1
        row,L=row_and_bound(P)
        target=winner(P)
        gap=costs[target]-total(P)-L
        def walk(D,seq,deltas,wt):
            T=winner(D)
            if P<=T:
                counts['histories']+=1
                counts['max_depth']=max(counts['max_depth'],len(seq))
                assert T==target
                assert sum(deltas)==costs[target]-Z
                if total(P)+L<=Z:
                    assert sum(deltas)<=gap
                assert (len(P),seq) not in seen
                seen.add((len(P),seq))
                y={a:b for a,b in x.items() if a not in D}
                for i in reversed(range(len(seq))):
                    e=seq[i]
                    D0=set(seq[:i])
                    def c(Q):
                        return sum(y[a] for a in Q-D0-{e})
                    a=min(c(Q) for Q in tours if D0<=Q and e not in Q)
                    b=min(c(Q) for Q in tours if D0<=Q and e in Q)
                    y[e]=a-b+deltas[i]
                    assert y[e]==x[e]
                    counts['restored']+=1
                assert y==x
                return wt
            H=P-T
            return sum(walk(D|{e},seq+(e,),deltas+(costs[winner(D|{e})]-costs[T],),
                            wt/len(H)) for e in H)
        assert walk(frozenset(),(),(),Fraction(1))==1
        if len(P)<n-2:
            for e in sorted(set(next(a for a in T if a[0]==row)
                                for T in tours if P<=T)):
                visit(P|{e})
    visit(frozenset())

for n in range(3,7):
    V=set(range(n))
    tours=[]
    for p in permutations(range(1,n)):
        q=(0,)+p
        tours.append(tuple(zip(q,q[1:]+(0,))))
    for d in range(1,n-1):
        forests=set(f for T in tours for f in permutations(T,d))
        assert len(forests)==factorial(n)//factorial(n-d)*(factorial(n-1)//factorial(n-d-1))
    for j in range(4):
        test(n)
print('PASS forced tours', ' '.join(f'{k}={v}' for k,v in counts.items()))
