"""Finite inverse, energy and run checks for exit pinning."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from random import Random

cnt = Counter()
rng = Random(193102)
def get_cycle(sigma, i):
    c=[i]
    while sigma[c[-1]]!=i:
        c.append(sigma[c[-1]])
    return tuple(c)

def all_cycles(sigma):
    used=set()
    for i in sigma:
        if i not in used:
            c=get_cycle(sigma,i)
            used.update(c)
            yield c

def check_inverse():
    for m in range(2,9):
        # Row i=m-1 is absent, label k=0 used j formerly.
        i,j,k=m-1,m-1,0
        # The identity phi* suffices by relabelling the columns.
        phi={x:x for x in range(m)}
        phi[i], phi[k]=k,j
        for sigma in permutations(range(m-1)):
            cycle=get_cycle(sigma,k)
            ell=len(cycle)
            hits={}
            for v in range(m-1):
                q=list(sigma)+[v]
                q[sigma.index(v)]=i
                lam={r:q[c] for r,c in phi.items()}
                ci=get_cycle(lam,i)
                cnt['insertions']+=1
                assert (v not in ci)==(v in cycle)
                if v in ci:
                    cnt['merged']+=1
                    continue
                s=len(ci)
                assert v==cycle[s%ell] and ci==(i,)+cycle[1:s]
                assert len(get_cycle(lam,k))==ell+1-s
                assert s not in hits
                hits[s]=v
                rest=[len(c) for c in all_cycles(lam) if i not in c and k not in c]
                allowed=min([(ell+1)//2]+rest)
                assert (s<=allowed)==(s==min(map(len,all_cycles(lam))))
                cnt['splits']+=1
            assert len(hits)==ell

def check_changes():
    for m in range(3,7):
        C=tuple(range(m))
        for _ in range(3):
            costs={(i,j):rng.randrange(2**46) for i in C for j in C}
            def price(a):
                return sum(costs[i,j] for i,j in a.items())
            AP=min((dict(enumerate(t)) for t in permutations(C)),key=price)
            for i in C:
                rows=[v for v in C if v!=i]
                for j in C:
                    if AP[i]==j: continue
                    cols=[u for u in C if u!=j]
                    child=min((dict(zip(rows,t)) for t in permutations(cols)),key=price)
                    delta=costs[i,j]+price(child)-price(AP)
                    assert delta>0
                    assert price(AP)-price(child)+delta==costs[i,j]
                    k=next(x for x in C if AP[x]==j)
                    H={x for x in rows if AP[x]!=child[x]}
                    assert k in H
                    for q0 in permutations(C):
                        q=dict(enumerate(q0))
                        M={r:q[AP[r]] for r in C}
                        ci=get_cycle(M,i)
                        if q[j] in ci or len(ci)>min(map(len,all_cycles(M))): continue
                        lab={c:(q[j] if q[c]==i else q[c]) for c in cols}
                        child_label={r:lab[child[r]] for r in rows}
                        pstar={r:AP[i] if r==k else AP[r] for r in rows}
                        sigma={r:lab[pstar[r]] for r in rows}
                        assert q[j]==get_cycle(sigma,k)[len(ci)%len(get_cycle(sigma,k))]
                        cnt['pin_tests']+=1
                        for c in all_cycles(child_label):
                            if len(c)<len(ci):
                                cnt['new_short']+=1
                                assert not H.isdisjoint(c)
                            if H.isdisjoint(c):
                                assert get_cycle(M,c[0])==c
    assert cnt['new_short']>0

def check_runs():
    # Use all relative orders of continuous priorities.
    for h in range(1,6):
        for d in range(1,6):
            mass=Counter()
            for s in product(range(1,h+1),repeat=d):
                denom=factorial(d)
                for b in s:
                    denom*=b
                ns=Counter()
                for priorities in permutations(range(d)):
                    word=tuple(zip(s,priorities))
                    ns[sum(x>y for x,y in zip(word,word[1:]))]+=1
                for r,num in ns.items():
                    mass[r]+=Fraction(num,denom)
                    cnt['priority_words']+=num
            H=sum(Fraction(1,k) for k in range(1,h+1))
            for q in range(d):
                left=sum(mass[r] for r in range(q+1))
                right=(H*(q+1))**d/factorial(d)
                assert left<=right
                if q==0:
                    assert left==right
                cnt['run_bounds']+=1

if __name__=='__main__':
    check_inverse()
    check_changes()
    check_runs()
    print('PASS exit pinning', ' '.join(f'{k}={cnt[k]}' for k in sorted(cnt)))
