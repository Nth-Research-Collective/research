"""Exact two-colour check for cubic bases. No random draws or fitted parameters.

Route 1 enumerates ordinary lifts modulo fibre relabelling, then counts
complements of perfect matchings with a fixed omission inventory.
Route 2 fixes red, enumerates compatible joint tables, exposes the common
bijections, contracts paths and counts the two independent completions.
Also checks (4) and (7) directly. All finite identities use exact integers.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, prod
from ham_exact import K4, THREE, orbits, split


def partition(n,edges):
    parent = list(range(n))
    parts = n
    def find(x):
        while parent[x]!=x:
            x = parent[x]
        return x
    for x,y in edges:
        i,j = find(x),find(y)
        if i!=j:
            parent[i] = j
            parts -= 1
    return parts, [find(i) for i in range(n)]


def direct(base,n):
    """Cubic covers are complements of perfect matchings."""
    tree,chords = split(base)
    g = len(tree)+1
    N = n*g
    total = y1 = y2 = x1 = x2 = 0
    for ps,w in orbits(n,len(chords)):
        edge = []
        incidence = [[] for _ in range(N)]
        for e,((u,v),p) in enumerate(zip(tree+chords,(tuple(range(n)),)*len(tree)+ps)):
            for i,j in enumerate(p):
                a,b = n*u+i,n*v+j
                incidence[a].append((b,e,len(edge)))
                incidence[b].append((a,e,len(edge)))
                edge.append((a,b))
        quotas = [n//3]*len(base)
        omitted = [False]*len(edge)
        def visit(bits):
            nonlocal xx,yy
            if not bits:
                yy += 1
                xx += partition(N,(p for i,p in enumerate(edge) if not omitted[i]))[0]==1
                return
            first = bits & -bits
            for b,e,j in incidence[first.bit_length()-1]:
                if (bits>>b)&1 and quotas[e]:
                    quotas[e] -= 1
                    omitted[j] = True
                    visit(bits^first^(1<<b))
                    quotas[e] += 1
                    omitted[j] = False
        xx = yy = 0
        visit((1<<N)-1)
        total += w
        x1 += w*xx
        y1 += w*yy
        x2 += w*xx*xx
        y2 += w*yy*yy
    assert total==factorial(n)**len(chords)
    return tuple(Q(z,total) for z in (y1,y2,x1,x2))


def wirings(blocks):
    left = tuple(x for a,b in blocks for x in a)
    for perms in product(*(permutations(b) for a,b in blocks)):
        yield tuple(zip(left,(y for p in perms for y in p)))


def successes(labels,blocks):
    roots = {v:i for i,v in enumerate(sorted(set(labels)))}
    pts = [roots[v] for v in labels]
    return sum(partition(len(roots),((pts[a],pts[b]) for a,b in edges))[0]==1
               for edges in wirings(blocks))


def planted(base,n):
    g = 1+max(max(e) for e in base)
    N = n*g
    k = n//3
    m = len(base)
    M = factorial(n)//factorial(k)**3
    inc = [tuple(e for e,ends in enumerate(base) if v in ends) for v in range(g)]
    red = [tuple(e for e in row for _ in range(k)) for row in inc]
    used = [tuple(tuple(n*v+i for i in range(n) if red[v][i]!=e) for v in ends)
            for e,ends in enumerate(base)]
    y1 = Q(M**g,comb(n,2*k)**m)
    x1 = y1*Q(successes(list(range(N)),used),factorial(2*k)**m)
    # Group blue assignments by joint type. Permutations within equal red
    # classes act freely on labels and preserve the number of successful wirings.
    choices = []
    for r in red:
        tab = Counter(tuple(z for j in range(0,n,k) for z in sorted(blue[j:j+k]))
                      for blue in set(permutations(r)))
        assert sum(tab.values())==M
        choices.append(tab.items())
    both = both_ham = identical_ham = blocked = exposures = 0
    ratio7 = Q()
    for cols in product(*choices):
        blue,weights = zip(*cols)
        mult = prod(weights)
        pool = [[] for _ in range(4)]
        for e,ends in enumerate(base):
            classes = []
            for v in ends:
                side = [[] for _ in range(4)]
                for i in range(n):
                    side[int(red[v][i]!=e)+2*int(blue[v][i]!=e)].append(v*n+i)
                classes.append(side)
            if list(map(len,classes[0]))!=list(map(len,classes[1])):
                break
            for group,pair in zip(pool,zip(*classes)):
                group.append(pair)
        else:
            unused,r,b,common = pool
            h = [len(a) for a,z in common]
            ratio7 += Q(mult,M**g)*prod(Q(comb(n,2*k),comb(2*k,j)*comb(k,2*k-j)) for j in h)
            free = prod(factorial(len(a)) for a,z in unused)
            exclusive = prod(factorial(len(a)) for a,z in r)
            weight = mult*free
            for edges in wirings(common):
                exposures += 1
                both += weight*exclusive**2
                parts,labs = partition(N,edges)
                if len(edges)==N:
                    # Identical covers: the exceptional diagonal matters at small n.
                    if parts==1:
                        both_ham += weight
                        identical_ham += weight
                elif parts!=N-len(edges):
                    blocked += weight*exclusive**2
                else:
                    both_ham += weight*successes(labs,r)*successes(labs,b)
    norm = Q(M**g,factorial(n)**m)
    y2,x2 = norm*both,norm*both_ham
    assert norm*identical_ham==x1
    assert y2==ratio7*y1*y1
    print(f'  common exposures={exposures}, E[X^2]/E[Y^2]={Q(both_ham,both)}, '
          f'pair mass blocked by a common cycle with exclusives={Q(blocked,both)}')
    return y1,y2,x1,x2


if __name__=='__main__':
    for name,edges,n in [('K4',K4,3),('triple',THREE,3),('triple',THREE,6)]:
        print(f'{name}, n={n}, equal pair counts')
        q = direct(edges,n)
        t = planted(edges,n)
        assert q==t,(q,t)
        print('  direct = planted, (EY, EY^2, EX, EX^2) =',', '.join(map(str,q)))
