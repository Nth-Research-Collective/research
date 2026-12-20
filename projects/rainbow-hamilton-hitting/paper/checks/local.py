#!/usr/bin/env python3
"""Local expansion, exposure after stripping, and entropy candidates."""
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb


def cube(n):
    return tuple(product(*[range(i*n,(i+1)*n) for i in range(3)]))


def pm(H, classes):
    x,y,w=classes
    return [frozenset(zip(x,p,q)) for p in permutations(y) for q in permutations(w)
            if all(e in H for e in zip(x,p,q))]


def classes_after(n, removed):
    return [tuple(v for v in range(i*n,(i+1)*n) if v not in removed) for i in range(3)]


def star():
    K=cube(2)
    tests=0
    for mask in range(1<<len(K)):
        H={e for i,e in enumerate(K) if mask>>i&1}
        m=len(pm(H,classes_after(2,set())))
        weights={Z:len(pm(H,classes_after(2,Z))) for Z in K}
        assert sum(weights[e] for e in H)==2*m
        for e in H:
            assert len(pm(H-{e},classes_after(2,set())))==m-weights[e]
        for Z in K:
            for j,x in enumerate(Z):
                new=Z[:j]+(x^1,)+Z[j+1:]
                assert weights[new]==sum(len(pm(H,classes_after(2,set(new)|set(e))))
                                         for e in H if e[j]==x and set(e).isdisjoint(new))
                tests+=1
    print("all 256 subgraphs of the 2-cube, replacement tests =",tests)


def strip():
    # Enumerate all six-edge systems on three classes of size 3. Inspect
    # nonempty low sets with disjoint covering edges, one low vertex each.
    K=cube(3)
    seen=defaultdict(set)
    for H in combinations(K,6):
        deg=Counter(v for e in H for v in e)
        if len(deg)!=9:
            continue
        S=frozenset(v for v in deg if deg[v]<2)
        if not S:
            continue
        chosen=[e for e in H if not S.isdisjoint(e)]
        if len(chosen)!=len(S) or len(set().union(*chosen))!=3*len(chosen):
            continue
        U=frozenset().union(*chosen)
        exposed=frozenset(e for e in H if not U.isdisjoint(e))
        if len(chosen)!=1:
            continue
        seen[S,exposed].add(frozenset(H)-exposed)
    records=nontrivial=0
    for (S,exposed),actual in seen.items():
        U=next(e for e in exposed if not set(e).isdisjoint(S))
        avail=classes_after(3,U)
        legal=list(product(*avail))
        residual=set()
        for T in combinations(legal,6-len(exposed)):
            deg=Counter(v for e in exposed.union(T) for v in e)
            if all(deg[v]>=2 for part in avail for v in part):
                residual.add(frozenset(T))
        assert residual==actual
        nontrivial+=int(len(actual)>1)
        records+=1
    assert nontrivial>0
    print("strip n=3 m=6 h=2 systems=%d records=%d multiple completions=%d" %
          (comb(27,6),records,nontrivial))


def entropy():
    n=4
    K=cube(n)
    P=tuple(zip(*classes_after(n,set())))
    # For the complete cube any perfect matching is equivalent to this one.
    total=0
    for mask in range(1,9):
        H={e for i,e in enumerate(K) if (7*i+3)%11<=mask}.union(P)
        deg=Counter(pair for e in H for pair in combinations(e,2))
        kappa=max(deg.values())
        exceptions=[e for e in H if len({u%n for u in e})<3]
        assert len(exceptions)<=3*n*kappa
        for t in (Fraction(1,4), Fraction(1,2), Fraction(3,4)):
            expected=0
            for x in range(n):
                for r in range(n):
                    for before in combinations([v for v in range(n) if v!=x],r):
                        prob=(1-t)**r*t**(n-1-r)
                        used=set().union(*(P[i] for i in before))
                        expected+=prob*sum(e[0]==x and used.isdisjoint(e) for e in H)
            assert expected==sum(t**(len({v%n for v in e})-1) for e in H)
            assert expected<=len(H)*t**2+3*n*kappa
            total+=1
    print("entropy candidate-count checks =",total)


if __name__=="__main__":
    star()
    strip()
    entropy()
    print("local checks passed")
