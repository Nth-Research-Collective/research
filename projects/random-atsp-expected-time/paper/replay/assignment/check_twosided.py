"""Exhaustive small-instance audit of the two-sided split and certificate.
Costs are integers. A class is represented by all of its members.
"""
import heapq
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from random import Random
stats=Counter()
rng=Random(190171)

def cycles(p):
    seen=set()
    for v in p:
        if v in seen: continue
        w=v
        a=[]
        while w not in seen:
            seen.add(w)
            a.append(w)
            w=p[w]
        assert w==v
        yield tuple(a)

@lru_cache(None)
def all_perms(n):
    return tuple((p,len(tuple(cycles(dict(enumerate(p)))))==1)
                 for p in permutations(range(n)))

def paths(n,F):
    f=dict(F)
    assert len(f)==len(F)==len(set(f.values()))
    consumed=set(f.values())
    out={}
    total=0
    for v in range(n):
        if v in consumed: continue
        path=[v]
        while path[-1] in f: path.append(f[path[-1]])
        out[path[-1]]=tuple(path)
        total+=len(path)
    if total==n: return out
    return None

def audit(F,obs):
    rows,cols=map(set,zip(*F))
    allnodes=[v for cycle in obs for v in cycle]
    v=len(allnodes)
    assert len({p[0] for p in allnodes})==v
    assert len({p[-1] for p in allnodes})==v
    assert v<=len(F)
    for a in allnodes:
        for b in allnodes:
            if set(a)&set(b):
                assert set(a)<=set(b) or set(b)<=set(a)
    marked={}
    unmarked=set()
    f=dict(F)
    for cy in obs:
        z=0
        for a,b in zip(cy,cy[1:]+cy[:1]):
            i,j=a[-1],b[0]
            assert i in rows and j in cols
            if f[i]==j:
                marked[a]=b
            else:
                unmarked.add((i,j))
                z+=1
        assert z>0
    assert len(unmarked)==v-len(marked)
    assert not unmarked.intersection(F)
    starts=set(allnodes)-set(marked.values())
    assert len(starts)==len(unmarked)
    join={}
    heads={p[0]:p for p in starts}
    unm=dict(unmarked)
    for a in starts:
        b=a
        while b in marked: b=marked[b]
        join[a]=heads[unm[b[-1]]]
    assert len(tuple(cycles(join)))==len(obs)
    stats['certificates']+=1
    stats['marked']+=len(marked)
    stats['unmarked']+=len(unmarked)
    stats['multi']+=len(obs)>=2

def solve(cost,K):
    n=len(cost)
    a=sorted((sum(cost[i][j] for i,j in enumerate(p)),p,tour)
             for p,tour in all_perms(n))
    Z=next(y for y,_,tour in a if tour)
    seen=set()
    heap=[]
    serial=0
    def push(F,obs,cl,ranked):
        nonlocal serial
        serial+=1
        heapq.heappush(heap,(cl[0][0],serial,F,obs,cl,ranked))
    push((),(),a,False)
    while heap:
        key,_,F,obs,cl,ranked=heapq.heappop(heap)
        assert key<=Z
        y,p,t=cl[0]
        if not ranked:
            assert F not in seen
            seen.add(F)
            if F: audit(F,obs)
        if t:
            assert y==Z
            stats['solves']+=1
            return
        P=paths(n,F)
        wire={v[0]:e for e,v in P.items()}
        c=min(cycles({i:wire[p[i]] for i in P}),key=lambda z:(len(z),min(z)))
        if ranked or len(c)>K:
            children=defaultdict(list)
            for x in cl[1:]:
                k=next(i for i in range(n) if x[1][i]!=p[i])
                children[k].append(x)
            for child in children.values(): push(F,obs,child,True)
            stats['ranked']+=1
            continue
        rows=set(c)
        cols={P[i][0] for i in rows}
        patterns=defaultdict(list)
        for x in cl:
            pattern=tuple((i,j) for i,j in enumerate(x[1])
                          if i in rows or j in cols)
            patterns[pattern].append(x)
        for pattern,child in patterns.items():
            assert len(c)<=len(pattern)<=2*len(c)
            G=tuple(sorted(F+pattern))
            if len(G)==n:
                assert len(child)==1
                if child[0][2]: push(G,obs,child,True)
                continue
            if paths(n,G) is None:
                assert not any(tour for _,_,tour in child)
                stats['rejected']+=1
                continue
            assert all(x[1][i]==j for x in child for i,j in G)
            assert len(child)==factorial(n-len(G))
            C=tuple(P[i] for i in c)
            push(G,obs+(C,),child,False)
    raise AssertionError('lost all tours')

for n in range(2,5):
    for bits in product((0,1),repeat=n*(n-1)):
        it=iter(bits)
        cost=tuple(tuple(next(it) if i!=j else (sum(bits)+i)%2
                         for j in range(n)) for i in range(n))
        for K in (1,2): solve(cost,K)
for n in range(3,8):
    for j in range(16):
        t=(2,7,65536)[j%3]
        cost=[[rng.randrange(t) for _ in range(n)] for _ in range(n)]
        if j%4==0:
            for i in range(n): cost[i][i]=0
        for K in (1,2,4): solve(cost,K)
assert all(stats[k] for k in ('marked','multi','ranked','rejected'))
print('PASS two-sided', ' '.join('%s=%s'%(k,stats[k]) for k in sorted(stats)))
