"""Integer reconstruction of both marked translations and deleted-price
reflections. Exhaustive feasible permutations for small matrices."""
from itertools import permutations, product
from collections import Counter
from random import Random
from math import factorial
from fractions import Fraction

rng = Random(3380127)
stats = Counter()


def blocks(n):
    P = list(permutations(range(n)))
    costs = {(i,j):rng.randrange(1<<48) for i,j in product(range(n),repeat=2)}
    def val(p,y):
        return sum(y.get(e,0) for e in enumerate(p))
    totals = {p:val(p,costs) for p in P}
    assert len(set(totals.values()))==len(P)
    starts = [0,1,3,4]
    groups = [range(a,b) for a,b in zip(starts,starts[1:])]
    for prefix in permutations(range(n),starts[-1]):
        def family(i):
            return [p for p in P if p[:starts[i]]==prefix[:starts[i]]]
        AP = [min(family(i), key=totals.get) for i in range(len(starts))]
        changes = [[(r,prefix[r]) for r in block if AP[i][r]!=prefix[r]]
                   for i,block in enumerate(groups)]
        increments = [totals[q]-totals[p] for p,q in zip(AP,AP[1:])]
        D = sum(n*u*v for u,v in zip(starts[1:],increments))
        for marks in product(*changes):
            def forced(p):
                return all(p[i]==j for i,j in marks)
            opt = [min(totals[p] for p in family(i) if forced(p)) for i in range(len(starts))]
            Dstar = sum(n*u*(c-b) for u,b,c in zip(starts[1:],opt,opt[1:]))
            assert Dstar<=D
            y = {e:c for e,c in costs.items() if e not in marks}
            for i in reversed(range(len(groups))):
                r,j = marks[i]
                b = min(val(p,y) for p in family(i+1))
                a = min(val(p,y) for p in family(i) if p[r]!=j)
                y[r,j]=increments[i]+a-b
                assert y[r,j]==costs[r,j]
                stats['marked_prices']+=1
            assert y==costs
            stats['marked_patterns']+=1


def cycle(p,i):
    group = [i]
    while p[group[-1]]!=i:
        group.append(p[group[-1]])
    return tuple(group)


def deletions(n):
    E = tuple(product(range(n),repeat=2))
    prices = {e:rng.randrange(1<<44) for e in E}
    fill = 1<<55
    P = tuple(permutations(range(n)))
    def val(p,y):
        return sum(y[e] for e in enumerate(p))
    def walk(B,sequence,profile,delta):
        y=B.copy()
        reveal=set()
        for t in reversed(range(len(sequence))):
            i,j=sequence[t]
            a=min(val(p,y) for p in P)
            y[i,j]=0
            parent=min((p for p in P if p[i]==j), key=lambda p:val(p,y))
            b=val(parent,y)
            y[i,j]=a-b-delta[t]
            assert y[i,j]==prices[i,j]
            g=cycle(parent,i)
            assert len(g)<=profile[t]
            reveal.update(parent[u] for u in g)
            assert len(reveal)<=sum(profile[t:])
            stats['reflected_prices']+=1
        assert y==prices
        stats['deletion_prefixes']+=1
        opt=min(P,key=lambda p:val(p,B))
        g=min((cycle(opt,i) for i in range(n)),key=lambda p:(len(p),p[0]))
        if len(g)==n or len(sequence)==3:
            return
        cutoff=max(profile[-1] if profile else 1,1<<(len(g)-1).bit_length())
        for i in g:
            e=i,opt[i]
            child=B.copy()
            child[e]=fill
            inc=min(val(p,child) for p in P)-val(opt,B)
            assert inc>0
            walk(child,sequence+[e],profile+[cutoff],delta+[inc])
    walk(prices,[],[],[])


def mass():
    for n in range(3,7):
        P=list(permutations(range(n)))
        # A distinct forced assignment for each candidate is permitted.
        for rep in range(4):
            q=rng.choice(P)
            Y={e:rng.randrange(1<<36) for e in product(range(n),repeat=2)}
            cost={p:sum(Y[e] for e in enumerate(p)) for p in P}
            forced={(i,j):min((p for p in P if p[i]==j),key=cost.get)
                    for i,j in Y}
            for u in range(n+1):
                choices=[p for p in P if p[:u]==q[:u]]
                assert len(choices)==factorial(n-u)
                for b in range(1,n+1):
                    total=0
                    for (i,j),p in forced.items():
                        hits=sum(len(cycle(tuple(f[x] for x in p),i))<=b for f in choices)
                        if u<n and not (j<u and i in q[:u]):
                            assert hits*(n-u)<=b*len(choices)
                        total+=hits
                        stats['cell_tests']+=1
                    assert Fraction(total,len(choices))<=4*(n*b+u*u)
                    stats['proposal_tests']+=1


if __name__=='__main__':
    for _ in range(5):
        blocks(5)
    for n in range(4,7):
        for _ in range(12):
            deletions(n)
    mass()
    print("PASS restoration and masses", " ".join(f"{k}={stats[k]}" for k in sorted(stats)))

