"""Exhaustive finite branching on deterministic examples. No asymptotic assertions."""
from itertools import permutations
from functools import lru_cache
from random import Random
from math import factorial
from collections import Counter

def cycles(p):
    used=set()
    out=[]
    for start in sorted(p):
        if start in used:
            continue
        c=[]
        x=start
        while x not in used:
            used.add(x)
            c.append(x)
            x=p[x]
        assert x==start
        out.append(tuple(c))
    return out

def invert(q2,M,i,j,s):
    k=next(x for x in M if M[x]==j)
    assert i!=k
    v=k
    for t in range(s):
        v=q2[M[i if v==k else v]]
    q1=dict(q2)
    q1[next(c for c in q2 if q2[c]==v)]=i
    q1[j]=v
    return q1

def solve(n, seed, ties):
    rng=Random(seed)
    C=[[rng.randrange(2 if ties else 1000003) for j in range(n)] for i in range(n)]
    @lru_cache(None)
    def opt(rows,cols):
        v,m=min((sum(C[x][y] for x,y in zip(rows,P)),P) for P in permutations(cols))
        return v,dict(zip(rows,m))
    start=list(range(n))
    rng.shuffle(start)
    q=dict(enumerate(start))
    truth=min(sum(C[x][P[x]] for x in range(n))
              for P in permutations(range(n))
              if len(cycles({x:q[P[x]] for x in range(n)}))==1)
    def visit(q,parents,touched,last):
        rows=tuple(sorted(q.values()))
        cols=tuple(sorted(q))
        v,M=opt(rows,cols)
        cc=cycles({x:q[M[x]] for x in M})
        if len(cc)==1:
            return v
        S=min(cc,key=lambda x:(len(x),x))
        if not set(S)&touched:
            assert all(S in old for old in parents)
            assert not last or last<(len(S),S)
            last=len(S),S
            stat["persist"]+=1
        else:
            stat["hit"]+=1
        candidates=[]
        for i in S:
            for j in cols:
                if q[j] in S:
                    continue
                k=next(x for x in M if M[x]==j)
                q2={c:(q[j] if z==i else z) for c,z in q.items() if c!=j}
                assert invert(q2,M,i,j,len(S))==q
                stat['inverse']+=1
                v2,M2=opt(tuple(sorted(q2.values())),tuple(sorted(q2)))
                assert C[i][j]+v2>=v
                H={x for x in M2 if M[x]!=M2[x]}
                assert k in H
                assert H==({k}|{x for x in M2 if M2[x]!=(M[i] if x==k else M[x])})
                for T in cycles({x:q2[y] for x,y in M2.items()}):
                    if not set(T)&H:
                        assert T in cc
                if i in touched:
                    stat["row_hit"]+=1
                candidates.append(C[i][j]+visit(q2,parents+[cc],touched|H,last))
        return min(candidates)
    assert truth==visit(q,[],set(),None)
    stat["instances"]+=1

stat=Counter()
for n in range(2,8):
    for k in range(25):
        solve(n,1000*n+k,k%4==0)
assert stat["row_hit"] and stat["persist"]
print("PASS windows"," ".join(f"{key}={v}" for key,v in sorted(stat.items())))

