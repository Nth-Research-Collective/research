"""Exact full Hamilton-cycle moments over small lifts. Python 3.9+, stdlib.

Fix a spanning tree to identity by relabelling fibres, which preserves the
independent uniform distribution on the chords. Group chord tuples under
simultaneous conjugacy, weighting by orbit size. The generic cycle counter
extends paths from vertex 0 and divides by two orientations. Parallel
neighbours appear separately. All samples have at least three vertices.
For the bridge we also implement a cut decomposition to reach n=4.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, pi, sqrt


def det(rows):
    """Integer Bareiss determinant."""
    a = [list(row) for row in rows]
    n = len(a)
    if not n:
        return 1
    sign, den = 1, 1
    for k in range(n-1):
        if not a[k][k]:
            j = next((j for j in range(k+1,n) if a[j][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                num = a[i][j]*a[k][k]-a[i][k]*a[k][j]
                assert num % den == 0
                a[i][j] = num//den
        den = a[k][k]
    return sign*a[-1][-1]


def kernel(rows):
    """Integral lattice basis, imposing constraints one at a time.

    Euclid on the values of a constraint performs unimodular operations on
    the current basis. Drop the only vector where this value is nonzero.
    """
    k = len(rows[0])
    cols = [[int(i == j) for j in range(k)] for i in range(k)]
    for row in rows:
        val = [sum(a*b for a,b in zip(row,col)) for col in cols]
        for j in range(1,len(cols)):
            while val[j]:
                t = val[0]//val[j]
                val[0],val[j] = val[j],val[0]-t*val[j]
                cols[0],cols[j] = cols[j],[a-t*b for a,b in zip(cols[0],cols[j])]
        if val and val[0]:
            cols.pop(0)
    return cols


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def constants(edges):
    """Return Theorem 4 constants using exact rational arithmetic.

    If L is a matrix of basis columns, det(L^T H L)=V^2 det_H H.
    Compute det'(I-P) by multiplying one principal cofactor by 2m
    since P is doubly stochastic with a simple eigenvalue one.
    """
    g = 1+max(max(e) for e in edges)
    m = len(edges)
    d = 2*m//g
    b = comb(d,2)
    var = Q(2*(d-2),d*d)
    local = [[e for e,ends in enumerate(edges) if v in ends] for v in range(g)]
    assert all(len(inc) == d for inc in local)
    pairs = [(v,s) for v,inc in enumerate(local) for s in combinations(inc,2)]
    vertex = [[int(v == u) for v,s in pairs] for u in range(g)]
    ends = [[int(v == u and e in s) for v,s in pairs]
            for e,edge in enumerate(edges) for u in edge]
    agree = [[i-j for i,j in zip(a,b1)] for a,b1 in zip(ends[::2],ends[1::2])]
    basis = kernel(vertex+agree)
    assert all(not dot(x,r) for x in basis for r in vertex+agree)
    beta = len(basis)-g*(b-1)+m
    assert beta in (0,1)
    z = [[dot(x,r) for r in ends[::2]] for x in basis]
    h = [[b*var.numerator*dot(x,y)-var.denominator*dot(z[i],z[j])
          for j,y in enumerate(basis)] for i,x in enumerate(basis)]
    C2 = b**(g*b)*var**m * Q(var.numerator**len(h),det(h))
    # Incidences are indexed by 2*edge_number+side, even for parallel copies.
    vtx = [v for e in edges for v in e]
    B = [[int(vtx[i^1] == vtx[j] and j != (i^1)) for j in range(2*m)]
         for i in range(2*m)]
    assert all(sum(row)==d-1 for row in B)
    def char(t,sign,skip=0):
        return det([[t*(i==j)+sign*B[i][j] for j in range(skip,2*m)]
                    for i in range(skip,2*m)])
    prime = Q(2*m*char(d-1,-1,1),(d-1)**(2*m-1))
    relative = Q(char((d-1)**2,1),char((d-1)**2,-1))
    assert prime>0 and C2>0 and relative>=1 and (relative==1)==bool(beta)
    # e^(2 psi), clearing the half power in the entropy expression.
    rate2 = b*b * Q(2,d)**2 * Q(d-2,d)**(d-2)
    # Alternative closed form for the full mean, checked exactly.
    if beta:
        assert C2*prime == Q(2*g*(d-2),d)
    else:
        assert C2*Q(char(d-1,1),(d-1)**(2*m))==4
    return g,beta,C2,prime,relative,rate2


def prediction(c,n):
    g,beta,C2,prime,relative,rate2 = c
    mean2 = float(C2*prime*rate2**(g*n)) * (2*pi*n)**beta*pi/(4*g*n)
    return sqrt(mean2),mean2*float(relative)


def split(edges):
    g = max(max(e) for e in edges)+1
    tree,chords = [],[]
    labels = list(range(g))
    for u,v in edges:
        a,b = labels[u],labels[v]
        if a==b:
            chords.append((u,v))
        else:
            tree.append((u,v))
            labels = [a if x==b else x for x in labels]
    assert len(tree)==g-1
    return tree,chords


def orbits(n,k):
    """Representatives and multiplicities from a stabilizer chain."""
    perms = list(permutations(range(n)))
    def visit(chosen,group):
        if len(chosen)==k:
            yield chosen,len(perms)//len(group)
            return
        if len(group)==1:
            for rest in product(perms,repeat=k-len(chosen)):
                yield chosen+rest,len(perms)
            return
        seen = set()
        for p in perms:
            if p in seen:
                continue
            fixed = []
            for sigma in group:
                q = [0]*n
                for i,j in enumerate(p):
                    q[sigma[i]]=sigma[j]
                q = tuple(q)
                seen.add(q)
                if q==p:
                    fixed.append(sigma)
            yield from visit(chosen+(p,),fixed)
    yield from visit((),perms)


def shape(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i not in seen:
            j = i
            size = 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                size += 1
            lengths.append(size)
    return tuple(sorted(lengths))


def pattern_weights(edges,chords,n):
    """Permuting leaves of the fixed tree preserves the law of chord maps.

    Group tuples by their ordered list of permutation cycle types. Reversing
    a chord does not change its type. Tree-preserving base automorphisms
    biject the sets of tuples with any two related lists of types and
    preserve all counts. Use one list, with its orbit multiplicity.
    """
    if edges==K4:
        assert chords==list(combinations(range(1,4),2))
        # The three leaves induce all permutations of triangle edges.
        maps = list(permutations(range(3)))
    elif edges==K33 or edges==K44:
        d = 3 if edges==K33 else 4
        assert chords==list(product(range(1,d),range(d+1,2*d)))
        t = d-1
        maps = []
        for p,q in product(permutations(range(t)),repeat=2):
            for swap in (False,True):
                maps.append(tuple(q[j]*t+p[i] if swap else p[i]*t+q[j]
                                  for i,j in product(range(t),repeat=2)))
    else:
        return lambda ps: 1
    types = {p:shape(p) for p in permutations(range(n))}
    weights = {}
    def multiplicity(ps):
        signature = tuple(types[p] for p in ps)
        if signature not in weights:
            orbit = {tuple(signature[j] for j in a) for a in maps}
            weights.update(dict.fromkeys(orbit,0))
            weights[signature] = len(orbit)
        return weights[signature]
    return multiplicity


def graphs(edges,n,reduce=True):
    tree,chords = split(edges)
    g = len(tree)+1
    base = [[] for _ in range(n*g)]
    def insert(adj,u,v,p):
        for i,j in enumerate(p):
            adj[n*u+i].append(n*v+j)
            adj[n*v+j].append(n*u+i)
    for u,v in tree:
        insert(base,u,v,range(n))
    choices = orbits(n,len(chords)) if reduce else (
        (ps,1) for ps in product(permutations(range(n)),repeat=len(chords)))
    factor = pattern_weights(edges,chords,n) if reduce else (lambda ps: 1)
    for ps,weight in choices:
        weight *= factor(ps)
        if not weight:
            continue
        adj = [row[:] for row in base]
        for (u,v),p in zip(chords,ps):
            insert(adj,u,v,p)
        yield adj,weight


def hamilton(adj):
    n = len(adj)
    assert n>2
    visited = [False]*n
    visited[0] = True
    close = [row.count(0) for row in adj]
    def extend(v,left):
        if not left:
            return close[v]
        count = 0
        for u in adj[v]:
            if not visited[u]:
                visited[u] = True
                count += extend(u,left-1)
                visited[u] = False
        return count
    ways = extend(0,n-1)
    assert ways%2==0
    return ways//2


def hamilton_fast(adj):
    """Path DFS, with necessary edge choices for simple cubic graphs.

    At the current tip, a fresh neighbour that already lost one edge
    to an internal vertex must be selected now or it cannot be used at
    all. The starting vertex remains available for the closing edge.
    """
    if any(len(row)!=3 or len(set(row))!=3 for row in adj):
        return hamilton(adj)
    n = len(adj)
    masks = [sum(1<<u for u in row) for row in adj]
    bits = [1<<v for v in range(n)]
    def advance(x,inside):
        todo = masks[x] & ~inside & ~1
        if not todo:
            return int(inside | bits[x] | 1 == (1<<n)-1 and masks[x]&1)
        forced = -1
        for u in adj[x]:
            if todo & bits[u] and masks[u]&inside:
                if forced>=0:
                    return 0
                forced = u
        if forced>=0:
            return advance(forced,inside | bits[x])
        total = 0
        for u in adj[x]:
            if todo & bits[u]:
                total += advance(u,inside | bits[x])
        return total
    ways = sum(advance(v,0) for v in adj[0])
    assert ways%2==0
    return ways//2


def distribution(edges,n,reduce=True):
    freq = Counter()
    for adj,weight in graphs(edges,n,reduce):
        freq[hamilton_fast(adj) if reduce else hamilton(adj)] += weight
    return freq


K4 = list(combinations(range(4),2))
K33 = list(product(range(3),range(3,6)))
K44 = list(product(range(4),range(4,8)))
CUBE = [(i,i^j) for i in range(8) for j in (1,2,4) if i<(i^j)]
THREE = [(0,1)]*3
BLOCK = [e for e in K4 if e!=(0,1)]+[(0,4),(1,4)]
BRIDGE = BLOCK+[(u+5,v+5) for u,v in BLOCK]+[(4,9)]


def half_paths(adj,n):
    """Count half-lift spanning path covers indexed by terminal pairing.

    Only needed for n=2,3,4. Every segment starts at the smallest terminal
    of the prescribed pairing still to be joined. Its partner ends it.
    Other paired terminals are off limits. Unpaired terminals are ordinary
    internal vertices. This convention counts each cover once.
    """
    terminals = list(range(4*n,5*n))
    def count(pairs):
        used = [False]*len(adj)
        for u,v in pairs:
            used[u]=used[v]=True
        def walk(x,idx,left):
            target = pairs[idx][1]
            total = 0
            for y in adj[x]:
                if y==target:
                    if idx+1==len(pairs):
                        total += left==0
                    else:
                        total += walk(pairs[idx+1][0],idx+1,left)
                elif not used[y]:
                    used[y]=True
                    total += walk(y,idx,left-1)
                    used[y]=False
            return total
        return walk(pairs[0][0],0,len(adj)-2*len(pairs))
    result = [count((pair,)) for pair in combinations(terminals,2)]
    if n==4:
        a = terminals[0]
        for b in terminals[1:]:
            c,d = [i for i in terminals if i!=a and i!=b]
            result.append(count(((a,b),(c,d))))
    return tuple(result)


def bridge_distribution(n):
    """Glue two independent half lifts with identity bridge permutation.

    Two bridge edges require the same terminal subset on each side.
    Four bridge edges require *distinct* pairings to form one cycle.
    Retain full label information when grouping equivalent vectors.
    """
    assert 2<=n<=4
    dim = comb(n,2)
    # Average each representative over all sheet labels. Every vector
    # for the full orbit occurs with its stabilizer multiplicity.
    signatures = [((i,j),) for i,j in combinations(range(n),2)]
    if n==4:
        for i in range(1,n):
            signatures.append(((0,i),tuple(j for j in range(1,n) if j!=i)))
    relabel = []
    for p in permutations(range(n)):
        def move(s):
            return tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in s))
        relabel.append([signatures.index(move(s)) for s in signatures])
    sides = Counter()
    for adj,w in graphs(BLOCK,n):
        a = half_paths(adj,n)
        for order in relabel:
            sides[tuple(a[i] for i in order)] += w
    for a in sides:
        assert sides[a]%factorial(n)==0
        sides[a] //= factorial(n)
    freq = Counter()
    for a,u in sides.items():
        for b,v in sides.items():
            x = dot(a[:dim],b[:dim])+sum(a[dim:])*sum(b[dim:])-dot(a[dim:],b[dim:])
            freq[x] += u*v
    return freq


def main():
    cases = [('K4',K4,range(2,6)),('K3,3',K33,range(2,5)),
             ('bridge',BRIDGE,range(2,5)),('cube',CUBE,range(2,4)),
             ('K4,4',K44,[2]),('K5',list(combinations(range(5),2)),[2]),
             ('triple',THREE,range(2,9))]
    print('Exact X_all counts. A1, A2 are asymptotic predictions, R=E[X^2]/E[X]^2.')
    for name,edges,ns in cases:
        c = constants(edges)
        print(f'{name}  C^2={c[2]}  reduced={c[3]}  R_inf={c[4]} ({float(c[4]):.8f})',flush=True)
        if name=='triple':
            assert c[2]==Q(32,27) and c[3]==Q(9,8)
        if name=='K4':
            assert c[2]==Q(64,27)
        for n in ns:
            f = bridge_distribution(n) if name=='bridge' else distribution(edges,n)
            if (n==2 and name!='K4,4') or (n==3 and name in ['K4','triple']):
                assert f == distribution(edges,n,False)
            total = sum(f.values())
            assert total==factorial(n)**len(split(edges)[1])
            m1 = Q(sum(k*v for k,v in f.items()),total)
            m2 = Q(sum(k*k*v for k,v in f.items()),total)
            r = m2/m1**2
            assert m1>0 and r>=1
            if name=='triple' and n==2:
                assert m1==3
            p1,p2 = prediction(c,n)
            print(f'  n={n} cases={total} P(X>0)={1-Q(f[0],total)} M1={m1} M2={m2}'
                  f' A1={p1:.8f} A2={p2:.8f} M1/A1={float(m1)/p1:.6f}'
                  f' M2/A2={float(m2)/p2:.6f} R={float(r):.8f}',flush=True)


if __name__=='__main__':
    main()
