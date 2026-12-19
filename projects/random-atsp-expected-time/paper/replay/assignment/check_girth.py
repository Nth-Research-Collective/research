"""Finite checks for the adaptive girth proof. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, comb, prod

counts = Counter()


def cycles(p):
    left = set(range(len(p)))
    result = []
    while left:
        x = min(left)
        c = []
        while x in left:
            left.remove(x)
            c.append(x)
            x = p[x]
        result.append(tuple(c))
    return result


def multiply(p,s):
    return tuple(p[v] for v in s)


def turn(n,order):
    s = list(range(n))
    for u,v in zip(order,order[1:]+order[:1]):
        s[u] = v
    return tuple(s)


def parts(n,lo=1):
    if not n:
        yield ()
    for k in range(lo,n+1):
        for rest in parts(n-k,k):
            yield (k,)+rest


def normalize(n,profile):
    p = []
    start = 0
    for k in profile:
        p.extend(range(start+1,start+k))
        p.append(start)
        start += k
    return tuple(p)


def project(p,subset):
    result = {}
    dist = {}
    for i in subset:
        j = p[i]
        d = 1
        while j not in subset:
            j = p[j]
            d += 1
        result[i] = j
        dist[i] = d
    return result,dist


def test_bad():
    # Group by cycle type, then label all positions on each representative.
    for n in range(4,9):
        for profile in parts(n):
            p = normalize(n,profile)
            size = profile[0]
            limit = 2*size
            for ell in range(3,n+1):
                for sample in combinations(range(n),ell):
                    P,d = project(p,sample)
                    bad = {P[i] for i in sample if d[i]<limit and P[i]!=i}
                    b = len(bad)
                    if 4*b>ell:  # outside the nontrivial probability bound
                        continue
                    small = 0
                    for tail in permutations(sample[1:]):
                        sigma = turn(n,sample[:1]+tail)
                        q = multiply(p,sigma)
                        A,D = project(q,sample)
                        assert A=={i:P[sigma[i]] for i in sample}
                        assert D=={i:d[sigma[i]] for i in sample}
                        counts['switches']+=1
                        hit = False
                        for c in cycles(q):
                            W = set(c).intersection(sample)
                            if W and len(c)<limit:
                                assert W & bad and len(W-bad)<=1
                                counts['bad_cycles']+=1
                                hit = True
                        small += int(hit)
                    upper = Fraction(b,ell-1)
                    for j in range(2,b+2):
                        upper += Fraction((comb(b,j)+ell*comb(b,j-1))*factorial(j-1),
                                          prod(range(ell-j,ell)))
                    assert Fraction(small,factorial(ell-1))<=upper
                    counts['bad_bounds']+=1


def test_insertions():
    # Two prescribed cycles in arbitrary relative cyclic positions.
    for m in range(2,30):
        for h in range(1,12):
            n = h+m
            p = normalize(n,(m,h))
            for ell in range(1,m+1):
                ordered = tuple(j*m//ell for j in range(ell))
                for i in range(h):
                    v = m+i
                    join = turn(n,(v,)+ordered)
                    q = multiply(p,join)
                    assert (len(cycles(q))==1)==bool(ell%2)
                    counts['odd_joins' if ell%2 else 'even_controls']+=1


def test_pair_loss():
    # Every nonempty 3 x 3 origin incidence relation. Select two
    # distinct random destinations per sender from three destinations.
    for mask in range(1,1<<9):
        sets = [{j for j in range(3) if mask>>(3*i+j)&1} for i in range(3)]
        T = sum(map(len,sets))
        collision_pairs = sum(len(a&b) for a,b in combinations(sets,2))
        total = 0
        for lost in product(range(3),repeat=3):
            U = sum(len(set().union(*(sets[i] for i in range(3)
                                      if lost[i]!=j))) for j in range(3))
            total += U
        assert Fraction(total,27)>=2*T-Fraction(4,3)*collision_pairs
        counts['layer_relations']+=1


if __name__=='__main__':
    test_bad()
    test_insertions()
    test_pair_loss()
    print('PASS girth', ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
