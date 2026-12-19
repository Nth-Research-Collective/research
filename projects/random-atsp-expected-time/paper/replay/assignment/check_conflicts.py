"""Exact integer-cost checks on the sequential conflict reduction.
Test against direct simultaneous deletions and reconstruct the list
of candidate conflicts without seeing the ordinary row set.
"""
from collections import Counter
from itertools import permutations
from functools import lru_cache
from random import Random

rng=Random(150704)
counts=Counter()
for n in range(4,9):
    for sample in range(4):
        X=[[rng.randrange(1<<50) for j in range(n)] for i in range(n)]
        @lru_cache(maxsize=None)
        def optimum(R,C):
            rows=sorted(R)
            assert len(R)==len(C)
            scores=sorted((sum(X[i][j] for i,j in zip(rows,p)),p)
                          for p in permutations(sorted(C)))
            assert len(scores)==1 or scores[0][0]!=scores[1][0]
            return dict(zip(rows,scores[0][1]))
        Z=(frozenset(range(n)),)*2
        def delete(A,pair):
            R,C=A
            i,j=pair
            assert i in R and j in C
            return R-{i},C-{j}
        def without(A,T):
            return A[0]-set(T), A[1]-set(T.values())
        for _ in range(90):
            rows=rng.sample(range(n), n-1)
            groups=[([],[]) for g in range(rng.randrange(1,4))]
            for i in rows:
                rng.choice(groups)[rng.randrange(2)].append(i)
            A=Z
            chosen=[]
            for ordinary,exceptional in groups:
                old=optimum(*A)
                E=dict(zip(exceptional,rng.sample(sorted(A[1]-{old[i] for i in ordinary}),
                                                     len(exceptional))))
                A=without(A,{i:old[i] for i in ordinary})
                A=without(A,E)
                chosen.append((ordinary,E,A))
            terminal=A
            A=Z
            T={}
            S={}
            fixed=[]
            story=[]
            for ordinary,E,direct in chosen:
                old=optimum(*A)
                T.update({i:old[i] for i in ordinary})
                for pair in E.items():
                    fixed.append(pair)
                    while True:
                        old=optimum(*A)
                        assert all(old[i]==j for i,j in T.items())
                        B=delete(A,pair)
                        new=optimum(*B)
                        diff=[i for i in sorted(new) if old[i]!=new[i]]
                        hit=sorted(set(diff).intersection(T))
                        if not hit:
                            A=B
                            break
                        i=hit[0]
                        S[i]=T.pop(i)
                        A=delete(A,(i,S[i]))
                        story.append((len(fixed)-1,i))
                        counts['hits']+=1
                assert without(A,T)==direct
                counts['group_replays']+=1
            assert without(A,T)==terminal
            E0=without(without(Z,dict(fixed)),S)
            assert E0==A
            assert without(E0,{i:optimum(*E0)[i] for i in T})==terminal
            # Reconstruct the path from the physical array, the fixed list
            # of exceptional pairs and the conflict indices and rows alone.
            X0=Z
            h=0
            for e,pair in enumerate(fixed):
                while h<len(story) and story[h][0]==e:
                    i=story[h][1]
                    before=optimum(*X0)
                    after=optimum(*delete(X0,pair))
                    assert i in after and before[i]!=after[i]
                    X0=delete(X0,(i,before[i]))
                    h+=1
                X0=delete(X0,pair)
            assert h==len(story) and X0==E0
            counts['runs']+=1
            counts['hits_'+str(h)]+=1
assert counts['hits_2'] and counts['hits_3']
print('PASS conflicts', ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
