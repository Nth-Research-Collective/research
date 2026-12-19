"""Finite checks on the row-deletion transfer, including exact coordinate slopes.
All costs are integers, with one-unit variations too small to create ties.
No quadrature or asymptotic claims.
"""
from collections import Counter
from itertools import permutations, combinations
from random import Random
rng = Random(904382)
counts = Counter()


def experiment(n, groups):
    G = list(enumerate(groups))
    rows = tuple(v for I in groups for v in I)
    T = list(permutations(range(n)))
    scores = [[16*rng.randrange(10**12) for j in range(n)] for i in range(n)]
    prices = {M:sum(scores[i][j] for i,j in enumerate(M)) for M in T}
    assert len(set(prices.values())) == len(prices)
    weights = [n << (2*i) for i in range(len(groups))]
    fixed = rng.choice(T)
    moments = [dict(), {(rows[0]):fixed[rows[0]]},
               {i:fixed[i] for i in rows[::2]}]
    for F in moments:
        admissible = [x for x in T if all(x[i]==j for i,j in F.items())]
        prefixes = {}
        for x in sorted(admissible, key=prices.get):
            key = ()
            prefixes.setdefault(key,x)
            for I in groups:
                key += tuple(x[i] for i in I)
                prefixes.setdefault(key,x)
        pset = set(tuple(x[i] for i in rows) for x in admissible)
        for letters in sorted(pset):
            p = dict(zip(rows,letters))
            key=()
            M=[prefixes[key]]
            for I in groups:
                key += tuple(p[i] for i in I)
                M.append(prefixes[key])
            D = sum(w*(prices[y]-prices[x]) for w,x,y in zip(weights,M,M[1:]))
            edits={i:p[i] for g,I in G for i in I if p[i]!=M[g][i]}
            # Replay the reduced process without the required rows or columns.
            remrows=set(range(n))-set(F)
            remcols=set(range(n))-set(F.values())
            for g,I in G:
                rs=sorted(remrows)
                def cost(vals):
                    return sum(scores[i][j] for i,j in zip(rs,vals))
                winner=dict(zip(rs,min(permutations(remcols),key=cost)))
                assert all(M[g][i]==j for i,j in winner.items())
                for i in I:
                    if i in F:
                        continue
                    j=edits.get(i,winner[i])
                    assert p[i]==j
                    remrows.remove(i)
                    remcols.remove(j)
                counts['reduced_steps']+=1
            assert remcols==set(range(n))-set(letters)
            slope=0
            for g,I in G:
                for r in I:
                    c=p[r]
                    def increment(pr):
                        return sum(w*(pr[y]-pr[x]) for w,x,y in zip(weights,M,M[1:]))
                    plus={x:prices[x]+(x[r]==c) for x in admissible}
                    deriv=increment(plus)-D
                    predicted=sum((weights[h]-(weights[h-1] if h else 0))
                                  for h in range(g+1) if M[h][r]!=c)
                    assert deriv==predicted
                    assert 2*deriv>=weights[g]*(r in edits)
                    counts['slope_tests']+=1
                    if r in F:
                        assert deriv==0
                        continue
                    # At endpoint zero, impose the extra requirement.
                    endpoint={x:prices[x] - scores[r][c]*(x[r]==c) for x in admissible}
                    def Pvalue(forced):
                        layer=[x for x in admissible if not forced or x[r]==c]
                        vals=[min(endpoint[x] for x in layer)]
                        for I2 in groups:
                            layer=[x for x in layer if all(p[i]==x[i] for i in I2)]
                            vals.append(min(endpoint[x] for x in layer))
                        return sum(w*(b-a) for w,a,b in zip(weights,vals,vals[1:]))
                    assert Pvalue(True)<=Pvalue(False)<=D
                    counts['endpoint_tests']+=1
            counts['patterns']+=1
        counts['fixed_sets']+=1


for n in range(4,7):
    for _ in range(3):
        rs=list(range(n))
        rng.shuffle(rs)
        experiment(n,[rs[:1],rs[1:3],rs[3:n-1]])
print('PASS row transfer', ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
