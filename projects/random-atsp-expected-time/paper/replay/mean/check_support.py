"""Finite obstruction, order coupling, support, and swap checks. Python 3."""
from itertools import permutations, product
from math import factorial
from random import Random
from collections import Counter
from fractions import Fraction
rng = Random(921031)
checks = Counter()


def cycles(p):
    seen = set()
    result = []
    for v in range(len(p)):
        if v in seen:
            continue
        group = []
        while v not in seen:
            seen.add(v)
            group.append(v)
            v = p[v]
        result.append(tuple(group))
    return result


def obstacle():
    # All loops synthesized at the first crossing in their row.
    # Every product of the two cycles lies below every crossing tour.
    for m in range(4, 9):
        n = 4 + m
        A = tuple(range(4))
        B = tuple(range(4,n))
        x = [[0 if i==j else rng.randrange(100) if (i<4)==(j<4)
              else 500000+rng.randrange(1,51) for j in range(n)]
             for i in range(n)]
        for i,row in enumerate(x):
            first = next(y for y in row if y>500000)
            row[i] = 2*first-1000000
            assert 0<row[i]<=100
        def tours(V):
            for tail in permutations(V[1:]):
                q = V[:1]+tail
                yield tuple(sorted(zip(q,q[1:]+q[:1])))
        left,right = list(tours(A)),list(tours(B))
        assert len(left)==6 and len(right)==factorial(m-1)
        clauses = set(left[:2]+right[:2])
        survivors = 0
        for l,r in product(left,right):
            p = tuple(y for _,y in l+r)
            assert sum(x[i][p[i]] for i in range(n)) < 2*500000
            contained = {tuple(sorted((i,p[i]) for i in c)) for c in cycles(p)}
            assert contained=={l,r}
            survivors += not (contained & clauses)
            checks['products']+=1
        assert survivors==4*(factorial(m-1)-2)
        checks['survivors']+=survivors


def swaps():
    # Compare every subset with Kruskal on the permutation cycles.
    for n in range(2,13):
        for _ in range(150):
            p=list(range(n))
            rng.shuffle(p)
            order=list(range(n))
            rng.shuffle(order)
            sides=[(rng.randrange(6),i,j) for i,j in zip(order[::2],order[1::2])]
            def brute():
                for mask in range(1<<len(sides)):
                    q=p.copy()
                    value=0
                    for t,(weight,i,j) in enumerate(sides):
                        if mask>>t&1:
                            q[i],q[j]=q[j],q[i]
                            value+=weight
                    if len(cycles(q))==1:
                        yield value
            labels={v:i for i,g in enumerate(cycles(p)) for v in g}
            total=0
            q=p.copy()
            for w,i,j in sorted(sides):
                a,b=labels[i],labels[j]
                if a!=b:
                    total+=w
                    labels={v:(a if l==b else l) for v,l in labels.items()}
                    q[i],q[j]=q[j],q[i]
                    assert len(set(labels.values()))==len(cycles(q))
            value=total if len(set(labels.values()))==1 else None
            assert value==min(brute(),default=None)
            checks['swaps']+=1


def psi(edges,n):
    graph=[set() for _ in range(n*2)]
    for i,j in edges:
        graph[i].add(n+j)
        graph[n+j].add(i)
    found=set()
    result=1
    for i,g in enumerate(graph):
        if len(g)>=3:
            result*=len(g)
        if i not in found:
            todo=[i]
            component=set()
            while todo:
                u=todo.pop()
                if u not in component:
                    component.add(u)
                    todo.extend(graph[u]-component)
            found.update(component)
            if len(component)>=6 and all(len(graph[u])==2 for u in component):
                result*=2
    return result


def support():
    for n in range(3,8):
        V=tuple(range(n))
        E=[(i,j) for i,j in permutations(V,2)]
        aps=[p for p in permutations(V) if all(i!=p[i] for i in V)]
        groups={p:[sum(1<<i for i in c) for c in cycles(p) if len(c)<n] for p in aps}
        for it in range(15):
            costs={e:rng.randrange(4 if it%2 else 1000) for e in E}
            w={p:sum(costs[i,p[i]] for i in V) for p in aps}
            tours=[p for p in aps if not groups[p]]
            z=min(w[p] for p in tours)
            # Use only S tests, to test the activation argument independently.
            prices={e:-1 for e in E}
            for b in range(0,min(3,n)+1):
                for S in range(1<<n):
                    if bin(S).count('1')!=b:
                        continue
                    best={e:10**8 for e in E}
                    for p in aps:
                        if any(T&S==T for T in groups[p]):
                            continue
                        for e in enumerate(p):
                            best[e]=min(best[e],w[p])
                    prices={e:max(prices[e],best[e]) for e in E}
                assert all(max(prices[e] for e in enumerate(p))<=w[p] for p in tours)
                levels=sorted(set(prices.values()))
                old=1
                for h,u in enumerate(levels):
                    G={e for e in E if prices[e]<=u}
                    new=psi(G,n)
                    assert old<=new and u<=z
                    old=new
                    checks['graphs']+=1
                    c=min((w[p] for p in tours if set(enumerate(p))<=G),default=10**9)
                    if h+1==len(levels) or c<=levels[h+1]:
                        assert c==z
                        break
                checks['support']+=1


def coupling():
    for b in range(1,8):
        results=Counter()
        for t in range(1<<(2*b)):
            x=Fraction(t,1<<(2*b))
            for _ in range(b):
                x+=x
                if x>=1:
                    x-=1
            results[t>>b,x]+=1
        assert len(results)==1<<(2*b) and set(results.values())=={1}
        checks['locations']+=len(results)


if __name__=='__main__':
    obstacle()
    swaps()
    support()
    coupling()
    print('PASS support and obstruction', ' '.join(f'{k}={checks[k]}' for k in sorted(checks)))
