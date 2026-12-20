#!/usr/bin/env python3
"""Exact checks for Hamiltonicity in random lifts has no zero-one law.

Run python3 check_linial_lifts.py (standard library, Python 3.10+).
Exhaustive checks on the indicated finite ranges are not extrapolated to infinity.
An ordinary assertion failure stops the run. No data or network access required.
"""
import itertools as it
import math
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise SystemExit("Please run without -O: these checks require assertions.")

def falling(n, k):
    return math.factorial(n) // math.factorial(n-k)

@lru_cache(None)
def perms(n):
    return tuple(it.permutations(range(n)))

@lru_cache(None)
def blocks(p):
    """Cycles of a permutation as disjoint bit sets, ordered by least element."""
    left = (1 << len(p)) - 1
    result = []
    while left:
        i = (left & -left).bit_length()-1
        part = 0
        while left >> i & 1:
            part |= 1 << i
            left ^= 1 << i
            i = p[i]
        result.append(part)
    return tuple(result)

def hit(cycles, subset):
    return any(not (b & ~subset) for b in cycles)

def unions(cycles):
    results = [0]
    for b in cycles:
        results += [a | b for a in results]
    return results

def check_perm_lemma():
    # Set sizes determine the law, so test one canonical tuple per size list.
    for n in range(1, 8):
        hist = Counter(blocks(p) for p in perms(n))
        for k in range(1, n+1):
            for cuts in it.combinations(range(1, n+1), k):
                sets = [(1 << j)-(1 << i) for i,j in zip((0,)+cuts, cuts)]
                count = sum(w for cs,w in hist.items() if all(hit(cs,b) for b in sets))
                target = math.prod(b.bit_count() for b in sets)
                assert count * falling(n,k) == target * math.factorial(n)
        for length in range(1, n+1):
            assert sum(w for a,w in hist.items() if a[0].bit_count()==length) == math.factorial(n-1)
        for s in range(1, n):
            for t in range(1, n+1-s):
                ways = sum(w for cs,w in hist.items() if not (cs[0] & 2)
                           and cs[0].bit_count()==s and cs[1].bit_count()==t)
                assert ways == math.factorial(n-2)
                C, D = (1<<s)-1, (1<<(s+t))-(1<<s)
                F = ((1<<n)-1) ^ (C|D)
                if n >= 3:
                    both = cross = 0
                    for cs,w in hist.items():
                        if hit(cs,F):
                            continue
                        u,v = hit(cs,C), hit(cs,D)
                        both += w * (u and v)
                        cross += w * (not u and not v and hit(cs,C|D))
                    assert both == cross == s*t*(s+t-2)*math.factorial(n-3)
        # Check the squared truncation factor and the sign cancellation.
        assert sum((-1)**(1+len(blocks(p))) for p in perms(n)) == int(n==1)
        assert Q(8,9) < 1
        # For every block size s, use R = the block containing 1.
        # Check the short-proof bounds before taking their limits.
        assert sum(Q(s*(n-s),n**3) for s in range(1,n+1)) == Q(n*n-1,6*n*n)
        assert sum(Q(s*s,n**3) for s in range(1,n+1)) == Q((n+1)*(2*n+1),6*n*n)
    print("Cycle inclusion-exclusion and two-block identities passed through n=7.")

def path_cover(pi, sigma, tau, red):
    """Independent graph traversal. Suppress only the bypass interiors.

    The components on 6n vertices can have parallel edges. Return the terminal
    permutation 3 -> 6 or None if a closed component is present.
    """
    n = len(pi)
    parent = list(range(6*n))
    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    def link(u,i,v,j):
        a,b = find((u-1)*n+i),find((v-1)*n+j)
        if a == b:
            return False
        parent[a] = b
        return True
    for i in range(n):
        if not link(1,i,2,sigma[i]) or not link(4,i,5,tau[i]):
            return None
        if (red>>i)&1:
            chosen = ((1,i,2,i),(3,i,4,i),(5,i,6,i))
        else:
            chosen = ((2,i,3,i),(4,i,5,i),(6,i,1,pi[i]))
        for e in chosen:
            if not link(*e):
                return None
    right = {find(5*n+i): i for i in range(n)}
    assert len(right) == n
    assert set(right) == {find(i) for i in range(6*n)}
    out = tuple(right[find(2*n+i)] for i in range(n))
    assert sorted(out) == list(range(n))
    return out

def paths_and_bounds():
    for n in range(1,5):
        full = (1<<n)-1
        trials = math.factorial(n)**3
        good = lower = conflicts = pairs = extras = tested = 0
        relaxed = [0]*(n+1)
        for pi in perms(n):
            cs = blocks(pi)
            a = max([c for c in cs if c & 3],key=int.bit_count)
            for sigma,tau in it.product(perms(n), repeat=2):
                ss,tt = blocks(sigma),blocks(tau)
                feasible = False
                for red in unions(cs):
                    tested += 1
                    ok = not hit(ss,red) and not hit(tt,full^red)
                    actual = path_cover(pi,sigma,tau,red)
                    assert ok == (actual is not None)
                    if ok:
                        feasible = True
                        if red == a or red == (full ^ a):
                            # Count this pair of trial colors only once below.
                            assert all(bool((red>>i)&1) == bool((red>>j)&1)
                                       for i,j in enumerate(actual))
                good += feasible
                trial_ok = any(not hit(ss,R) and not hit(tt,full^R) for R in (a,full^a))
                assert not trial_ok or feasible
                lower += trial_ok
                z = sum(hit(ss,C) and hit(tt,C) for C in cs)
                conflicts += z
                pairs += z*(z-1)//2
                extra = 0
                for C,D in it.combinations(cs,2):
                    F = full ^ C ^ D
                    for v,w in ((tt,ss),(ss,tt)):
                        extra += int(hit(v,C) and hit(v,D) and not hit(v,F)
                                     and not any(hit(w,j) for j in (C,D,F)) and hit(w,C|D))
                assert extra <= 1 and not (extra and z) and not (feasible and (extra or z))
                extras += extra
                for m in range(n+1):
                    prefix = sum(cs[:m])
                    passing = any(not hit(ss,R) and not hit(tt,prefix^R) for R in unions(cs[:m]))
                    relaxed[m] += passing
                    assert not feasible or passing
        assert Q(conflicts,trials) == Q(n+1,2*n)
        if n>=2:
            assert Q(pairs,trials) == sum(Q(s*t,2*falling(n,2)**2)
                for s in range(1,n) for t in range(1,n+1-s))
            def f(s):
                return Q(2*s*(n-s),n*n)-Q(s*(n-s),n*(n-1))**2
            assert Q(lower,trials) == sum(f(s) for s in range(1,n+1))/n + sum(
                f(max(s,t))-f(s) for s in range(1,n) for t in range(1,n+1-s))/(n*(n-1))
        if n>=3:
            assert Q(extras,trials) == sum(Q(s*t*(s+t-2)**2,falling(n,3)**2)
                for s in range(1,n) for t in range(1,n+1-s))
        assert lower <= good <= trials-conflicts+pairs-extras
        assert (trials,tested,Q(good,trials)) == {
            1:(1,2,Q(0)), 2:(8,24,Q(1,8)),
            3:(216,864,Q(13,54)), 4:(13824,69120,Q(1411,4608))}[n]
        assert relaxed[-1] == good and relaxed == sorted(relaxed,reverse=True)
        for m,v in enumerate(relaxed):
            assert Q(v-good,trials)**2 <= Q(8,9)**m
        print(f"n={n}: q_n={Q(good,trials)}, {trials} permutation triples, {tested} colorings.")

def integrals():
    # Integrate monomials exactly over triangles via barycentric coordinates.
    fact = math.factorial
    def simplex(i,j):
        return Q(fact(i)*fact(j),fact(i+j+2))
    def gain(i,j):
        # Vertices (0,0), (0,1), (1/2,1/2). x=v/2, y=u+v/2, Jacobian 1/2.
        return sum(Q(math.comb(j,k),2**(1+i+j-k))*simplex(k,i+j-k)
                   for k in range(j+1))
    f = (0,2,-3,2,-1)
    initial = sum(Q(coef,i+1) for i,coef in enumerate(f))
    better = sum(coef*(gain(0,i)-gain(i,0)) for i,coef in enumerate(f))
    double = simplex(1,1)/2
    extra = simplex(3,1)+2*simplex(2,2)+simplex(1,3)
    assert (initial,better,double,extra)==(Q(3,10),Q(17,480),Q(1,48),Q(1,36))
    lo,hi = initial+better,1-Q(1,2)+double-extra
    assert Q(1,3)<lo==Q(161,480)<hi==Q(71,144)<Q(1,2)
    print("Exact integrals give", lo, "<= p <=", hi)

def mass_formula():
    # Check the inclusion-exclusion identity in the exponent of (4).
    for m in (1,2,3):
        colors = range(1<<m)
        weights = [Q(1,2**(i+1)) for i in range(m)]
        for fam in range(1,1<<(1<<m)):
            F = [s for s in colors if (fam >> s)&1]
            terms = Counter()
            val = Q(1)
            for j in range(1,len(F)+1):
                for chosen in it.combinations(F,j):
                    intersection = (1<<m)-1
                    for a in chosen:
                        intersection &= a
                    mass = sum((w for i,w in enumerate(weights) if intersection>>i & 1),Q(0))
                    terms[mass] += (-1)**(j+1)
                    val *= (1-mass)**((-1)**(j+1))
            assert 0 < val <= 1
            for k in (1,2,3,4):
                w = sum(math.prod(weights[i] for i in word)
                        for word in it.product(range(m),repeat=k)
                        if any(all(c>>i & 1 for i in word) for c in F))
                assert w == sum(coef*z**k for z,coef in terms.items())
    print("Marked-cycle mass identity passed for all families through m=3.")


def complete_lifts(n, order):
    """Normalize along a forest, retaining every other map.

    Trees can be relabelled to the identity starting from a root. Conditional on
    the tree, all other maps stay independent uniform. Compare an undirected
    DFS on the expanded lift with contraction and a separate directed search.
    """
    h = 1 if order == 12 else 3
    C = list(range(n))
    fixed = [(0,1),(1,2),(2,3),(3,4),(4,5),(0,6),(3,7),
             (2,8),(8,10),(5,9),(9,10+h)]
    bypass1,bypass2 = 6,7
    if order == 18:
        fixed += [(11,16),(16,14),(12,17),(17,15)]
    if order == 22:
        fixed += [(11,16),(16,17),(17,14),(12,18),(18,19),(19,15),
                  (6,20),(7,21)]
        bypass1,bypass2 = 20,21
    # For h=3 the fixed maps form a forest, and we enumerate all nine
    # remaining a-b maps. The independent representation remains uniform.
    opt = [(0,0)]*3 if h == 1 else list(it.product(range(h),repeat=2))
    def add(adj,u,v,p):
        for i,j in enumerate(p):
            a,b = u*n+i,v*n+j
            adj[a] |= 1<<b
            adj[b] |= 1<<a
    tree = [0]*(order*n)
    for u,v in fixed:
        add(tree,u,v,C)

    def has_cycle(adj, start, undirected=False):
        # All simple Hamilton cycles can be oriented from this vertex.
        # Parallel neighbors may be merged because length > 2.
        full = (1<<len(adj))-1
        # In an undirected graph every edge to a vertex with two distinct
        # neighbors is mandatory. Force the next step when it is still unvisited.
        forced = sum(1<<i for i,a in enumerate(adj) if undirected and a.bit_count()==2)
        def walk(i,left):
            if not left:
                return bool(adj[i] & (1<<start))
            avail = left & adj[i]
            if i != start and (avail & forced):
                avail &= forced
                if avail.bit_count()>1:
                    return False
            while avail:
                nxt = avail & -avail
                avail -= nxt
                if walk(nxt.bit_length()-1,left^nxt):
                    return True
            return False
        return walk(start,full^(1<<start))

    all_maps = []
    for maps in it.product(perms(n),repeat=len(opt)):
        adj = [0]*(order*n)
        for (u,v),p in zip(opt,maps):
            add(adj,10+u,10+h+v,p)
        all_maps.append((maps,adj))
    @lru_cache(None)
    def closes(maps, route):
        out = [0]*(h*n)
        for (u,v),p in zip(opt,maps):
            for i,j in enumerate(p):
                dest = j if v else route.index(j)
                out[u*n+i] |= 1<<(v*n+dest)
        return has_cycle(out,0)
    good = total = lift_count = 0
    for pi,sig,tau in it.product(perms(n),repeat=3):
        base = tree.copy()
        for u,v,p in [(5,0,pi),(bypass1,1,sig),(bypass2,4,tau)]:
            add(base,u,v,p)
        routes = {path_cover(pi,sig,tau,R) for R in unions(blocks(pi))}
        routes.discard(None)
        good += bool(routes)
        for maps,adj in all_maps:
            graph = [x|y for x,y in zip(base,adj)]
            actual = has_cycle(graph,8*n,True)
            predicted = any(closes(maps,r) for r in routes)
            assert actual == predicted
            total += 1
            lift_count += actual
    u = Q(sum(closes(m,tuple(C)) for m,_ in all_maps),len(all_maps))
    q = Q(good,len(perms(n))**3)
    prob = Q(lift_count,total)
    assert q*u <= prob <= q
    expected = {(12,2):(64,Q(7,64),Q(7,64),Q(1,8)),
                (12,3):(46656,Q(1027,5832),Q(83,432),Q(13,54)),
                (18,2):(4096,Q(59,512),Q(59,512),Q(1,8)),
                (22,2):(4096,Q(59,512),Q(59,512),Q(1,8))}
    if (order,n) in expected:
        assert (total,q*u,prob,q)==expected[order,n]
    print(f"Order {order}, n={n}: {total} normalized lifts, q_n*u={q*u} <= Pr(Ham)={prob} <= {q}.")

def moments():
    """Two independent counts for the exact first/second moment formulas.
    Directly enumerate all edge maps, then sum weighted overlap tables.
    """
    fact = math.factorial
    for h,n in [(1,3),(1,4),(1,5),(3,2)]:
        E = [(0,0)]*3 if h==1 else list(it.product(range(3),repeat=2))
        edges = [(i,h+j) for i,j in E]
        incident = [[i for i,e in enumerate(edges) if v in e] for v in range(2*h)]
        sizes = ([n//3+(i<n%3) for i in range(3)] if h==1 else
                 [int(i!=j) for i,j in E])   # another pair of the cyclic shifts
        opts = []
        masses = []
        for inc in incident:
            labels = tuple(e for e in inc for _ in range(sizes[e]))
            assert len(labels) == n
            opts.append(list(set(it.permutations(labels))))
            hist = Counter(tuple(sum(a==b==e for a,b in zip(x,y)) for e in inc)
                           for x,y in it.product(opts[-1],repeat=2))
            masses.append({k:Q(w,len(opts[-1])**2) for k,w in hist.items()})
            # Every full table has the factorial mass in the proof.
            tbls = Counter(tuple(sum(i==a and j==b for a,b in zip(x,y))
                            for i in inc for j in inc) for x,y in it.product(opts[-1],repeat=2))
            for cells,w in tbls.items():
                assert Q(w,len(opts[-1])**2) == Q(math.prod(fact(sizes[i])**2 for i in inc),
                                          fact(n)*math.prod(fact(z) for z in cells))
                assert cells[8] == 2*sizes[inc[2]]-n+sum(cells[i] for i in [0,1,3,4])
        # Direct count by giving each point exactly one outgoing arc.
        s1 = s2 = trials = 0
        tails = list(it.product(*opts[:h]))
        # For one type, relabel the head fibre by the inverse of the
        # first permutation. Each representative occurs n! times, and Y is
        # invariant under this relabelling (no single-cycle requirement).
        generators = ([tuple(range(n))],) + (perms(n),)*(len(E)-1) if h==1 else (perms(n),)*len(E)
        for wiring in it.product(*generators):
            count = 0
            for assignment in tails:
                seen = set()
                for lab in assignment:
                    for i,e in enumerate(lab):
                        seen.add((E[e][1],wiring[e][i]))
                count += len(seen)==h*n
            s1 += count
            s2 += count*count
            trials += 1
        ey = Q(math.prod(map(len,opts)),math.prod(math.comb(n,a) for a in sizes))
        assert ey == Q(s1,trials)
        ratio = Q(0)
        for k in it.product(*(range(max(0,2*a-n),a+1) for a in sizes)):
            numerator = math.prod(pdf.get(tuple(k[e] for e in inc),0)
                                  for inc,pdf in zip(incident,masses))
            denominator = Q(1)
            for a,x in zip(sizes,k):
                b = Q(math.comb(a,x)*math.comb(n-a,a-x),math.comb(n,a))
                assert Q(1,b)==Q(fact(x)*fact(a-x)**2*fact(n-2*a+x)*math.comb(n,a)**2,fact(n))
                denominator *= b
            ratio += numerator/denominator
        assert ratio*ey**2 == Q(s2,trials)
        print(f"D_{h}, n={n}: {trials} representatives, E[Y]={ey}, E[Y^2]={Q(s2,trials)}.")


def base_checks():
    """Build the three bases and both families. No graph library is used."""
    from collections import Counter
    from itertools import combinations, product

    def path(seq):
        return list(zip(seq, seq[1:]))

    def inspect(edges, order, size, delta, simple=True, bip=False):
        deg = Counter(x for e in edges for x in e)
        assert len(deg) == order and len(edges) == size and min(deg.values()) == delta
        assert all(x != y for x, y in edges)
        pairs = Counter(frozenset(e) for e in edges)
        if simple:
            assert max(pairs.values()) == 1
        else:
            assert [e for e in pairs if pairs[e] > 1] == [frozenset(('a1', 'b1'))]
            assert pairs[frozenset(('a1', 'b1'))] == 3
        adj = {x: set() for x in deg}
        for x, y in edges:
            adj[x].add(y)
            adj[y].add(x)
        color = {'3': 0}
        queue = ['3']
        for x in queue:
            for y in adj[x]:
                if y not in color:
                    color[y] = 1 - color[x]
                    queue.append(y)
        assert set(color) == set(adj)
        assert all(color[x] != color[y] for x, y in edges) == bip
        if bip:
            assert sum(color.values()) * 2 == order
        return adj, color

    cycle = path('1234561')
    links = [('3', 'x', 'a1'), ('6', 'y', 'b1')]
    external = [e for seq in links for e in path(seq)]
    hubs = list(product(('a1', 'a2', 'a3'), ('b1', 'b2', 'b3')))
    endpoints = [('1', '2'), ('4', '5'), ('a2', 'b2'), ('a3', 'b3')]
    for bip in (False, True):
        chains = []
        for j, (u, v) in enumerate(endpoints):
            middle = ['m%d' % j] + (['t%d' % j] if bip else [])
            chains.append(path([u] + middle + [v]))
        if not bip:
            small = cycle + external + chains[0] + chains[1] + [('a1', 'b1')] * 3
            adj, _ = inspect(small, 12, 17, 2, simple=False)
            deg = Counter(x for e in small for x in e)
            assert {x for x in deg if deg[x] == 2} == {'x', 'y', 'm0', 'm1'}
        base = cycle + external + hubs + [e for chain in chains for e in chain]
        size = 22 if bip else 18
        adj, color = inspect(base, size, size + 9, 2, bip=bip)
        assert Counter(map(len, adj.values())) == {2: size - 12, 3: 6, 4: 6}
        removed = links if bip else links[:1]
        old = set(adj) - {z for _, z, _ in removed}
        for r in range(3, 11):
            edges = [(u, v) for u, v in base if u in old and v in old]
            groups = []
            for u, z, v in removed:
                p = [z + 'P%d' % j for j in range(1, r + 2)]
                q = [z + 'Q%d' % j for j in range(1, r + 1)]
                groups.append((u, p, q, v))
                edges += list(product(p, q)) + [(u, p[0]), (p[1], v)]
                edges += [(a, b) for a in q for b in old if not bip or color[b] == color[z]]
            if bip:
                edges += list(product(groups[0][2], groups[1][2]))
                adj2, _ = inspect(edges, 4*r + 22, 3*r*r + 22*r + 31, r, bip=True)
            else:
                edges += list(combinations(groups[0][2], 2))
                adj2, _ = inspect(edges, 2*r + 18, r*r + 18*r + 27 + r*(r-1)//2, r)
            for u, p, q, v in groups:
                # Capacities per sheet. Equality uses every external link and all Q slots.
                outside = {(a, b) for a in p for b in adj2[a] if b not in q}
                assert outside == {(p[0], u), (p[1], v)}
                assert 2*len(p) == 2*len(q) + len(outside)
                route = [p[0]]
                for a, b in zip(q, p[2:] + [p[1]]):
                    route.extend([a, b])
                assert len(route) == len(set(route)) == len(set(p + q)) and set(route) == set(p + q)
                assert all(b in adj2[a] for a, b in path([u] + route + [v]))
            # After any < r deletions the clique or complete bipartite core
            # survives connected. Every vertex outside sees a whole r-set.
            cores = [set(g[2]) for g in groups]
            if bip:
                assert all(cores[1] <= adj2[a] for a in cores[0])
            else:
                assert all(cores[0] - {a} <= adj2[a] for a in cores[0])
            assert all(any(c <= adj2[a] for c in cores) for a in set(adj2).difference(*cores))
    print('Passed base graph checks for orders 12, 18, 22 and both families for r = 3,...,10.')



def hub_checks():
    """Check the local, matrix, cycle and last-exit computations, exactly."""
    from fractions import Fraction as Q
    from itertools import combinations, permutations, product
    from math import factorial, prod

    def eye(n):
        return [[Q(i == j) for j in range(n)] for i in range(n)]

    def tr(A):
        return sum(row[i] for i, row in enumerate(A))

    def trans(A):
        return list(map(list, zip(*A)))

    def mm(A, B):
        assert len(A[0]) == len(B)
        cols = trans(B)
        return [[sum(x*y for x, y in zip(a, b) if x and y)
                 for b in cols] for a in A]

    def scale(c, A):
        return [[c*x for x in a] for a in A]

    def add(A, B, c=1):
        assert len(A) == len(B) and len(A[0]) == len(B[0])
        return [[x+c*y for x, y in zip(a, b)] for a, b in zip(A, B)]

    def eliminate(A):
        # Gauss-Jordan over the rationals. The empty determinant is 1.
        n = len(A)
        M = [list(map(Q, row)) + e for row, e in zip(A, eye(n))]
        d = Q(1)
        for k in range(n):
            p = next((i for i in range(k, n) if M[i][k]), None)
            if p is None:
                return Q(0), None
            if p != k:
                M[k], M[p] = M[p], M[k]
                d = -d
            v = M[k][k]
            d *= v
            M[k] = [x/v for x in M[k]]
            for i in range(n):
                if i != k and M[i][k]:
                    a = M[i][k]
                    M[i] = [x-a*y for x, y in zip(M[i], M[k])]
        return d, [row[n:] for row in M]

    def det(A):
        return eliminate(A)[0]

    def cof(A, i):
        return det([row[:i]+row[i+1:] for j, row in enumerate(A) if i != j])

    def reduced(P):
        L = add(eye(len(P)), P, -1)
        return sum(cof(L, i) for i in range(len(P)))

    # Three equally likely incident colors. The co-occurrence indicator is
    # projected off its two margins before forming the residual Gram matrix.
    p, s = Q(1, 3), Q(2, 9)
    residual = [[((a == i)-p)*((b == i)-p)/s for a, b in product(range(3), repeat=2)]
                for i in range(3)]
    G = scale(Q(1, 9), mm(residual, trans(residual)))
    assert G == [[Q(1) if i == j else Q(1, 4) for j in range(3)] for i in range(3)]
    # Margin-preserving 2 by 2 moves generating the three diagonal unit vectors.
    for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        move = [[((a == i)-(a == j))*((b == i)-(b == k))
                 for b in range(3)] for a in range(3)]
        assert all(sum(row) == 0 for row in move+trans(move))
        assert [move[t][t] for t in range(3)] == eye(3)[i]

    # Rows and columns are the two edge statuses, unused and used.
    T = [[Q(sum((a == 0) == x and (a == 1) == y for a in range(3)),
            sum((a == 0) == x for a in range(3))) for y in (0, 1)] for x in (0, 1)]
    assert T == [[Q(1, 2), Q(1, 2)], [1, 0]]
    assert sum(a == b for a, b in product(range(3), repeat=2)) == 3

    for g in (1, 3):
        # Distinct labels for all three loops when g=1.
        E = [(0, 0)]*3 if g == 1 else list(product(range(3), repeat=2))
        m = len(E)
        adj = [[int(v == w) for w, z in E] for u, v in E]
        P = scale(p, adj)
        J = [[Q(1, m)]*m for _ in E]
        assert mm(P, P) == J
        K = add(scale(1-p, P), scale(p, mm(P, P)))
        assert K == add(scale(1-p, P), scale(p, mm(P, K)))
        assert mm(K, K) == J
        assert reduced(P) == reduced(K) == 1
        assert det(add(eye(m), P, -p)) == 1-p

        # Split into tails and heads. An incidence records a split vertex
        # and an edge label. F reverses an edge and U duplicates its coordinate.
        half = [(side*g+e[side], i) for side in range(2)
                for i, e in enumerate(E)]
        deg = {v: [i for w, i in half if v == w] for v in range(2*g)}
        assert all(len(a) == 3 for a in deg.values())
        U = [[int(i == j) for j in range(m)] for v, i in half]
        F = [[int(i == j and v != w) for w, j in half] for v, i in half]
        I = eye(2*m)
        assert mm(U, trans(U)) == add(I, F) and mm(trans(U), U) == scale(2, eye(m))
        block = [[G[deg[v].index(i)][deg[v].index(j)] if v == w else 0
                  for w, j in half] for v, i in half]
        # Direct nonbacktracking walk: cross the present edge, then
        # choose one of the two different incidences at the far endpoint.
        B = [[int(w == (i0[1]+g if v < g else i0[0]) and i != j)
              for w, j in half] for v, i in half for i0 in [E[i]]]
        assert mm(add(block, I, -1), F) == scale(Q(1, 4), trans(B))
        db, inv = eliminate(block)
        D0 = add(mm(mm(trans(U), inv), U), eye(m), -1)
        assert db*det(D0) == det(add(I, B, -Q(1, 4)))
        assert all(det([r[:k] for r in D0[:k]]) > 0 for k in range(1, m+1))

        # Directed and alternating shifts. Check traces both by matrix
        # products and by direct walks with a prescribed starting state.
        def closed_walks(M, length):
            nbr = [[j for j, x in enumerate(row) if x] for row in M]
            def count(start, i, t):
                if not t:
                    return int(i == start)
                return sum(count(start, j, t-1) for j in nbr[i])
            return sum(count(i, i, length) for i in range(len(M)))

        Dpow, Bpow, Tpow, Ppow = eye(m), I, eye(2), eye(m)
        for ell in range(1, 9):
            Dpow, Bpow = mm(Dpow, adj), mm(Bpow, B)
            Tpow, Ppow = mm(Tpow, T), mm(Ppow, P)
            nd, nb = closed_walks(adj, ell), closed_walks(B, ell)
            assert nd == tr(Dpow) == 3**ell and nb == tr(Bpow)
            assert tr(Ppow) == 1 and (ell % 2 == 0 or nb == 0)
            # A directed word has one candidate incidence each at tail
            # and head. Its all-selected state is the only forbidden one.
            states = [1-p, p]
            directed = sum(prod(word) for word in product(states, repeat=ell)
                           if any(x != p for x in word))
            assert directed == 1-p**ell
            assert tr(Tpow) == 1+(-Q(1, 2))**ell
            assert Q(nd, ell)*(directed-1)**2 == tr(Ppow)*p**ell/ell
            assert Q(nb, 2*ell)*(tr(Tpow)-1)**2 == Q(tr(Bpow), 2*ell*4**ell)

    # Every balanced, positive-degree directed type matrix of order 1..3
    # with 1..6 labelled paths. A wiring bijects arrivals to departures
    # within each type. Compare its empirical fraction of single circuits
    # with both the last-exit cofactor and the reduced determinant formulas.
    arrays = wirings = 0
    for t in range(1, 4):
        for total in range(t, 7):
            for bars in combinations(range(total+t*t-1), t*t-1):
                cuts = (-1,)+bars+(total+t*t-1,)
                cells = [b-a-1 for a, b in zip(cuts, cuts[1:])]
                A = [cells[i*t:(i+1)*t] for i in range(t)]
                d = list(map(sum, A))
                if not min(d) or d != list(map(sum, trans(A))):
                    continue
                arcs = [(i, j) for i in range(t) for j in range(t)
                        for _ in range(A[i][j])]
                arrival = [[k for k, (u, v) in enumerate(arcs) if v == i]
                           for i in range(t)]
                out = [[k for k, (u, v) in enumerate(arcs) if u == i]
                       for i in range(t)]
                good = count = 0
                for choices in product(*(permutations(a) for a in out)):
                    nxt = [None]*total
                    for row, perm in zip(arrival, choices):
                        for x, y in zip(row, perm):
                            nxt[x] = y
                    k, length = nxt[0], 1
                    while k != 0:
                        k = nxt[k]
                        length += 1
                    good += length == total
                    count += 1
                assert count == prod(factorial(x) for x in d)
                L = [[(d[i] if i == j else 0)-A[i][j] for j in range(t)]
                     for i in range(t)]
                W = [[Q(x, d[i]) for x in row] for i, row in enumerate(A)]
                assert all(Q(good, count) == cof(L, i)/prod(d) for i in range(t))
                assert Q(good, count) == reduced(W)/total
                arrays += 1
                wirings += count
    print("Hub identities passed for both bases,", arrays, "typed arrays and", wirings, "wirings.")



if __name__ == '__main__':
    base_checks()
    check_perm_lemma()
    paths_and_bounds()
    mass_formula()
    integrals()
    for order in [12,18,22]:
        complete_lifts(2,order)
    complete_lifts(3,12)
    moments()
    hub_checks()
    print('All finite checks passed.')
