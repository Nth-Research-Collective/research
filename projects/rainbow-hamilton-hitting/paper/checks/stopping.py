#!/usr/bin/env python3
"""Exact K4 audits of the stopping-time comparison and palette averaging.

All arithmetic is integer or rational. Colors and times in the examples are
finite test data. They do not approximate or prove any asymptotic statement.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial

EDGES = tuple(combinations(range(4), 2))
# An undirected K4 Hamilton cycle is the complement of a perfect matching.
CYCLES = tuple(tuple(i for i in range(6) if i not in (a,b))
               for a,b in combinations(range(6),2)
               if set(EDGES[a]).isdisjoint(EDGES[b]))
assert len(CYCLES) == 3
CAP, EARLY = 14, 4
SLOTS = (1, 5, 9, 13, 14)
CLIPS = (Q(1,2), Q(1), Q(3,2), Q(4))


def stop(history):
    """History consists of (time, pair index, color) tuples, possibly parallel."""
    degrees = [0]*4
    seen = set()
    for t,i,c in sorted(history):
        if t > CAP:
            break
        a,b = EDGES[i]
        degrees[a] += 1
        degrees[b] += 1
        seen.add(c)
        if min(degrees) >= 2 and len(seen) >= 4:
            return t, True
    return CAP, False


def number(history, time):
    choices = [[] for _ in EDGES]
    for t,i,c in history:
        if t <= time:
            choices[i].append(c)
    return sum(len(set(cols)) == 4 for cycle in CYCLES
               for cols in product(*(choices[i] for i in cycle)))


def backgrounds(q):
    # Distinct, absent, and repeated edges away from tested pair 01.
    # Include a genuine advance destroying a rainbow cycle, and a cap tie.
    for seq in [
        ((2,1,0),(4,2,1),(6,3,2),(8,4,3),(10,5,0)),
        ((2,2,0),(4,4,1),(6,5,2),(8,1,3),(12,3,2)),
        ((2,1,0),(4,2,1),(6,3,2),(14,4,3),(15,5,0)),
        ((2,1,0),(3,1,0),(4,2,1),(6,3,2),(8,4,3),(9,4,3),(10,5,0)),
        ((2,1,0),(4,2,1),(6,3,2),(8,4,0),(10,5,1)),
        ((2,1,2),(4,5,3),(6,4,0)),
        ((2,1,0),(4,1,1),(6,3,2),(10,5,3),(12,2,0),(16,4,0)),
        ((2,1,0),(4,3,1),(6,2,0),(8,5,3),(10,3,2),(12,4,1)),
        ((1,1,0),(2,4,1),(3,3,2),(4,2,2),(5,5,q-1)),
        ((2,5,q-1),(4,5,2),(6,3,1),(8,1,3),(10,2,2),(12,4,0)),
        (),
    ]:
        yield seq


def comparison():
    stats = Counter()
    for q in (4,5,6):
        marks = tuple((t,0,c) for t in SLOTS for c in range(q))
        for base in backgrounds(q):
            s0,_ = stop(base)
            x0 = number(base,s0)
            endpoints = [sum(t<=EARLY and v in EDGES[i] for t,i,c in base)
                         for v in EDGES[0]]
            seen = {c for t,i,c in base if t<=EARLY}
            single = {}
            for a in marks:
                sa,_ = stop(base+(a,))
                inc = number(base+(a,),s0)-x0
                assert inc >= 0 and sa <= s0
                xa = number(base+(a,),sa)
                if s0>EARLY and min(endpoints)>=2 and a[2] in seen:
                    assert sa == s0
                    stats['safe marks'] += 1
                single[a] = (inc,xa,int(sa<s0))
            alpha = Q(sum(v[2] for v in single.values()),len(marks))
            for r in range(4):
                # Multisets include exact repeats. Multinomial weights restore
                # the ordered uniform list law, including coincident times.
                total=exceptional=0
                for V in combinations_with_replacement(marks,r):
                    mult = factorial(r)
                    for k in Counter(V).values():
                        mult //= factorial(k)
                    total += mult
                    s,hit = stop(base+V)
                    assert s<=s0
                    x = number(base+V,s)
                    fixed = number(base+V,s0)
                    assert x<=fixed==x0+sum(single[a][0] for a in V)
                    exc = sum(single[a][2] for a in V)
                    exceptional += mult*exc
                    stats['lists'] += 1
                    stats['ordered lists'] += mult
                    stats['positive counts'] += int(x>0)
                    stats['advances'] += int(s<s0)
                    stats['lost cycles'] += int(x<x0)
                    stats['unmet by cap'] += int(not hit)
                    stats['hit exactly at cap'] += int(hit and s==CAP)
                    for L in CLIPS:
                        # Multiply F_L throughout by the numerator, so all
                        # quantities in the comparisons are exact integers.
                        top,scale = L.numerator,L.denominator
                        f0=min(top,scale*x0)
                        actual=min(top,scale*x)
                        at_s0=min(top,scale*fixed)
                        concave=f0+sum(min(top,scale*(x0+single[a][0]))-f0 for a in V)
                        linear=f0+sum(min(top,scale*single[a][1])-f0 for a in V)
                        bound=linear+(top*exc if r>=2 else 0)
                        assert actual<=at_s0<=concave
                        assert actual<=bound
                        if r<=1:
                            assert actual==bound
                        stats['positive correction needed'] += int(actual>linear)
                        stats['clipped comparisons'] += 1
                assert total == len(marks)**r
                assert exceptional == total*r*alpha
                stats['mark multisets by length'] += comb(len(marks)+r-1,r)
            # For a Poisson(T) list, factoring T^j/j! exp(-T) gives
            # E[#exceptional; size>=2]=T alpha (1-exp(-T)).
            # Check the corresponding shifted factorial identity exactly.
            for j in range(2,12):
                assert alpha*j/factorial(j) == alpha/factorial(j-1)
    assert stats['lists']==stats['mark multisets by length']
    assert all(stats[k]>0 for k in ('positive counts','advances','lost cycles',
               'unmet by cap','hit exactly at cap','positive correction needed','safe marks'))
    print('capped comparison: q=4,5,6; 11 backgrounds each; list lengths 0..3')
    for label in sorted(stats):
        print(' ',label,'=',stats[label])


ABSENT, OPEN = -2,-1

def patterns(prefix=(),used=0):
    # Canonical labels of resolved colors in order of first occurrence.
    # Every partial simple K4 coloring for any q reduces to one such state.
    if len(prefix)==6:
        yield prefix
        return
    for v in range(ABSENT, used+1):
        yield from patterns(prefix+(v,), max(used,v+1))


def component_sizes(vertices,pairs):
    groups=[{i} for i in vertices]
    for i,j in pairs:
        p=next(a for a in groups if i in a)
        r=next(a for a in groups if j in a)
        if p is not r:
            p.update(r)
            groups.remove(r)
    return tuple(len(g) for g in groups)


def binary_audit():
    # z^X has a useful positive expansion. A surviving cycle with two
    # open positions i,j contributes z + (1-z)*1[colors i,j equal].
    # Expand the product, including all parallel constraints separately.
    states=assignments=pgfs=strict=0
    for P in patterns():
        states+=1
        open_ids=[i for i,c in enumerate(P) if c==OPEN]
        r=len(open_ids)
        known=len(set(P)-{ABSENT,OPEN})
        always=0
        pairs=[]
        for C in CYCLES:
            if any(P[i]==ABSENT for i in C):
                continue
            fixed=[P[i] for i in C if P[i]>=0]
            unresolved=[i for i in C if P[i]==OPEN]
            if len(fixed)!=len(set(fixed)) or len(unresolved)>2:
                continue
            if len(unresolved)<2:
                always+=1
            else:
                pairs.append(tuple(unresolved))
        terms=[]
        for t in range(len(pairs)+1):
            for S in combinations(pairs,t):
                terms.append((t,component_sizes(open_ids,S)))
        rows=Counter()
        for coins in product((0,1),repeat=r):
            data=list(P)
            for i,b in zip(open_ids,coins):
                data[i]=known+b
            x=sum(ABSENT not in [data[i] for i in C] and
                  len({data[i] for i in C})==4 for C in CYCLES)
            y=len(set(data)-{ABSENT})>=4
            rows[sum(coins),x,int(y)]+=1
            assignments+=1
        # Use common denominator 6^r for the binary law and 6^3
        # for z^X, so every comparison here is integral.
        def profile(a):
            den=6**r
            mono=lambda sizes: prod_int(a**s+(6-a)**s for s in sizes)
            dist=Counter()
            cover=0
            for (u,x,y),count in rows.items():
                m=count*a**u*(6-a)**(r-u)
                dist[x]+=m
                cover+=y*m
            assert sum(dist.values())==den
            failure=0 if always else mono(component_sizes(open_ids,pairs))
            assert dist[0]==failure
            if known+int(r>0)>=4:
                expected_cover=den
            elif known==2 and r>=2:
                expected_cover=den-a**r-(6-a)**r
            else:
                expected_cover=0
            assert cover==expected_cover
            gens=[]
            for j in (1,3,5):
                direct=sum(m*j**x*6**(3-x) for x,m in dist.items())
                component=sum(j**(always+len(pairs)-t)*(6-j)**t*mono(parts)
                              for t,parts in terms)*6**(3-always-len(pairs))
                assert direct==component
                gens.append(direct)
            return failure,cover,gens
        fair=profile(3)
        for a in (0,1,2,4,5,6):
            biased=profile(a)
            assert fair[0]<=biased[0] and fair[1]>=biased[1]
            for f,g in zip(fair[2],biased[2]):
                assert f<=g
                strict+=int(f<g)
                pgfs+=1
    assert strict>0
    print('two-color averaging: all K4 graph and label patterns up to renaming')
    print('  states =',states,'binary assignments =',assignments)
    print('  z=1/6,1/2,5/6 comparisons =',pgfs,'strict =',strict)


def prod_int(vals):
    ans=1
    for v in vals:
        ans*=v
    return ans


if __name__=='__main__':
    comparison()
    binary_audit()
    print('stopping-time and palette checks passed')
