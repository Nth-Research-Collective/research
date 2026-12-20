#!/usr/bin/env python3
"""Exact finite cross-checks for the Potts separator paper. Python 3.9+.

No external packages or input data. Run with python3 check_simon.py.
These checks do not replace the proofs of the universal bounds and limits.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def partition(vertices, links):
    """Compute components by directly merging sets."""
    parts = [{a} for a in vertices]
    for i, j in links:
        left = next(a for a in parts if i in a)
        right = next(a for a in parts if j in a)
        if left != right:
            parts.remove(right)
            left.update(right)
    return tuple(sorted(tuple(sorted(a)) for a in parts))


def cluster(pi, z):
    return next(frozenset(b) for b in pi if z in b)


def restrict(pi, subset):
    return tuple(sorted(tuple(sorted(set(a) & subset))
                        for a in pi if set(a) & subset))


def pairs(pi):
    return [(b[0], w) for b in pi for w in b[1:]]


def states(vertices, edges, q):
    for mask in range(1 << len(edges)):
        links, weight = [], F(1)
        for i, (x, y, v) in enumerate(edges):
            if mask >> i & 1:
                links.append((x, y))
                weight *= v
        pi = partition(vertices, links)
        yield links, pi, weight * F(q) ** len(pi)


def total(rows):
    return sum(w for _, _, w in rows)


def expectation(rows, f):
    return sum(w * f(pi) for _, pi, w in rows) / total(rows)


def tau(rows, x, y):
    return expectation(rows, lambda pi: y in cluster(pi, x))


def ratio(rows, x, y, W):
    return tau(rows, x, y) / sum(tau(rows, x, w)*tau(rows, w, y) for w in W)


def test_cycle():
    E = [(a, (a+1) % 4, 1) for a in range(4)]
    G = list(states(range(4), E, 9))
    assert len(G) == 16 and total(G) == 10008
    assert tau(G, 0, 2) == F(23, 1112)
    for x in (0, 2):
        for w in (1, 3):
            assert tau(G, x, w) == F(113, 1112)
    assert ratio(G, 0, 2, [1, 3]) == F(12788, 12769) > 1
    # Separate spin-space enumeration, without the FK expansion.
    z = a = b = 0
    for spins in product(range(9), repeat=4):
        wt = 2 ** sum(spins[i] == spins[j] for i, j, _ in E)
        z += wt
        a += wt * (spins[0] == spins[2])
        b += wt * (spins[0] == spins[1])
    assert z == total(G)
    assert (9*F(a, z)-1)/8 == tau(G, 0, 2)
    assert (9*F(b, z)-1)/8 == tau(G, 0, 1)
    print("C4 at q=9, v=1: FK and spin sums agree, ratio = 12788/12769")


def test_wiring(q):
    # An inhomogeneous graph with triangles, a nontrivial left interior,
    # and edges in the separator. The first exploration ignores W-W edges.
    L, W, R = {0, 1}, {2, 3, 4}, {5}
    V = L | W | R
    E = [(0, 1, 2), (0, 2, F(1, 3)), (1, 2, 3), (1, 3, F(1, 2)),
         (0, 4, 5), (2, 3, 2), (3, 4, 4), (2, 5, 1),
         (3, 5, F(2, 5)), (4, 5, F(7, 2))]
    G = list(states(V, E, q))
    x, y = 0, 5
    M = max(F(q)**(j-1)/j for j in range(1, len(W)+1))
    grouped = defaultdict(list)
    for links, pi, wt in G:
        B = cluster(partition(V, [(a,b) for a,b in links if {a,b} & L]), x)
        grouped[B].append((links, pi, wt))
    for B, rows in grouped.items():
        U = B & W
        if not U:
            assert tau(rows, x, y) == 0
            continue
        VH = V - (B & L)
        EH = [(a,b,v) for a,b,v in E if {a,b} <= VH and
              not ({a,b} & L and {a,b} & B)]
        H = list(states(VH, EH, q))

        def tilt(pi):
            return F(q) ** (len(U) - len(restrict(pi, U)))

        def count(pi):
            return len(U & cluster(pi, y))

        base = expectation(H, tilt)
        meet = expectation(H, lambda pi: tilt(pi) * (count(pi) > 0))/base
        assert meet == tau(rows, x, y)
        assert meet <= M * sum(tau(H, w, y) for w in U)
        assert all(tau(H, w, y) <= tau(G, w, y) for w in U)
        by_D = defaultdict(list)
        for h in H:
            by_D[cluster(h[1], y)].append(h)
        for D, part in by_D.items():
            j = len(U & D)
            if j:
                assert expectation(part, tilt) <= F(q)**(j-1) * base
    assert ratio(G, x, y, W) <= M
    print(f"Two explorations at q={q}: verified all {len(grouped)} left clusters")


def test_gluing(q):
    W = {1, 2, 3}
    L, R = {0, 4} | W, {5, 6} | W
    EL = [(0, 4, 2), (4, 1, F(3, 2)), (4, 2, 3), (0, 3, 1), (2, 3, 1)]
    ER = [(5, 6, 1), (6, 3, F(4, 3)), (6, 2, 5), (5, 1, 2), (1, 3, 3)]
    direct = defaultdict(F)
    for _, pi, wt in states(L | R, EL + ER, q):
        direct[pi] += wt
    glued = defaultdict(F)
    for _, a, wa in states(L, EL, q):
        for _, b, wb in states(R, ER, q):
            pi = partition(L | R, pairs(a)+pairs(b))
            delta = len(restrict(pi, W))-len(restrict(a, W))-len(restrict(b, W))
            assert len(pi) == len(a)+len(b)+delta
            glued[pi] += wa * wb * F(q)**delta
    assert direct == glued


def test_ideal(q, k, p):
    W = set(range(1, k+1))
    x, y = 0, k+1
    rows = []
    for a, b in product((False, True), repeat=2):
        A = partition(W | {x}, [(x, w) for w in W] if a else [])
        B = partition(W | {y}, [(y, w) for w in W] if b else [])
        P = partition(W | {x, y}, pairs(A)+pairs(B))
        mult = F(q)**(k + len(P)-len(A)-len(B))
        assert mult == (F(q)**(k-1) if a and b else 1)
        rows.append(([], P, mult * (p if a else 1-p) * (p if b else 1-p)))
    Q = F(q)**(k-1)
    D = 1 + (Q-1)*p*p
    assert D == total(rows)
    assert tau(rows, x, y) == Q*p*p/D
    for w in W:
        assert tau(rows, x, w) == tau(rows, w, y) == (p+(Q-1)*p*p)/D
    assert ratio(rows, x, y, W) == Q*D/(k*(1+(Q-1)*p)**2)
    if q >= 2:
        assert ratio(rows, x, y, W) <= Q/k


def test_networks(q):
    u, v = F(2, 5), F(9, 7)
    def effective(V, E):
        disconnected = connected = 0
        for _, pi, wt in states(V, E, q):
            if 1 in cluster(pi, 0):
                connected += wt / q
            else:
                disconnected += wt / (q*q)
        return connected / disconnected
    s = effective(range(3), [(0,2,u), (2,1,v)])
    assert s == u*v/(q+u+v)
    assert s/(q+s) == u/(q+u)*v/(q+v)
    assert effective(range(2), [(0,1,u), (0,1,v)]) == u+v+u*v
    # Four internally disjoint length-two paths.
    E = [(i,j,u) for i in (0,1) for j in range(2,6)]
    assert effective(range(6), E) == (1+u*u/(q+2*u))**4-1


def test_coloring(q):
    n, u = 5, F(7, 13)
    def Z(m, r):
        return total(states(range(m), [(i,j,u) for i,j in
                                       combinations(range(m), 2)], r))
    value = Z(n, q)
    assert value == sum(comb(n,m)*(1+u)**comb(m,2)*Z(n-m,q-1)
                        for m in range(n+1))
    assert value >= q**n*(1+u/q)**comb(n,2)
    a = 1/q
    # First derivative at 1/q has logarithm of 1, and second vanishes.
    assert (1-a)/(a*(q-1)) == 1
    assert -1/a-1/(1-a)+q*q/(q-1) == 0
    third = 1/(a*a) - 1/(1-a)**2
    assert third == q*q*(1-1/(q-1)**2) > 0
    for x in [F(1, 7), F(2, 3), F(4, 5)]:
        assert x*x+(1-x)**2/(q-1)-1/q == q/(q-1)*(x-1/q)**2


def test_restricted(q):
    L = {0, 1, 2, 3, 4}
    W = {1, 2, 3, 4}
    R = {1, 2, 3, 4, 5}
    x, y = 0, 5
    EL = [(0,1,1), (0,2,2), (1,3,1), (2,3,2), (0,4,2)]
    ER = [(1,5,2), (1,2,1), (4,5,1), (2,4,2), (3,5,2)]
    k = len(W)
    def tilt(a, b, ab):
        return q**(k-len(restrict(a, W))-len(restrict(b, W))+len(restrict(ab, W)))

    first = list(states(L, EL, q))
    second = list(states(R, ER, q))
    full = list(states(L | R, EL+ER, q))
    D = q**k * total(full)/(total(first)*total(second))
    left = defaultdict(F)
    product_weights = defaultdict(F)
    for _, a, wa in first:
        B = cluster(a, x)
        left[B] += wa
        for _, b, wb in second:
            ab = partition(L | R, pairs(a)+pairs(b))
            if y in cluster(ab, x):
                product_weights[B] += wa*wb*tilt(a,b,ab)
    for B in left:
        U = W & B
        if not U:
            assert product_weights[B] == 0
            continue
        E0 = [(i,j,v) for i,j,v in EL if not {i,j} & B]
        H = list(states(L | R, E0+ER, q))
        H1 = list(states(L, E0, q))
        D0 = q**k * total(H)/(total(H1)*total(second))
        assert D0 <= D
        conditional = product_weights[B]/(left[B]*total(second)*D)
        alternative = D0/D * expectation(H, lambda pi:
              q**(len(U)-len(restrict(pi, U))) * bool(cluster(pi, y) & U))
        assert conditional == alternative
    bound = 1 if q == 2 else max(q**(k-1)/k, q**(k-2))
    assert tau(full,x,y) <= bound*sum(tau(first,x,w)*tau(full,w,y) for w in W)
    for k in range(2, 9):
        W = set(range(1, k+1))
        R = W | {k+1, k+2}
        b = partition(R, [(1,k+1)]+[(i,k+2) for i in range(2,k+1)])
        p = F(1, 101)
        out = []
        for active in (False,True):
            a = partition(W|{0}, [(0,i) for i in W] if active else [])
            ab = partition(R|{0}, pairs(a)+pairs(b))
            factor = tilt(a,b,ab)
            assert factor == (q**(k-2) if active else 1)
            out.append(([],ab,factor*(p if active else 1-p)))
        P = q**(k-2)*p/(1-p+q**(k-2)*p)
        assert tau(out,0,k+1) == P
        assert tau(out,1,k+1) == 1
        assert all(tau(out,i,k+1) == P for i in range(2,k+1))
        assert P / (p*sum(tau(out,w,k+1) for w in W)) == P/(p*(1+(k-1)*P))


def check_three_colors():
    """Clique histogram sum. Every rounding is outwards on positive quantities."""
    from decimal import (Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING,
                         Underflow, Overflow, Subnormal)
    n = 2400
    def sums(mode):
        with localcontext() as ctx:
            ctx.prec = 28
            ctx.rounding = mode
            for sig in (Overflow, Underflow, Subnormal):
                ctx.traps[sig] = True
            base = D(873) / D(872)
            col = []
            for d in range(4):
                power = D(1)
                for _ in range(d):
                    power *= base
                f = [D(1)]
                for i in range(1,n+1):
                    f.append(f[-1]*power/i)
                    power *= base
                col.append(f)
            a,b,c,e = col
            A = B = C = D(0)
            for i in range(n+1):
                r = n-i
                X = Y = Z = D(0)
                for j in range(r+1):
                    k = r-j
                    X += a[j]*a[k]
                    Y += b[j]*a[k]
                    Z += b[j]*b[k]
                A += e[i]*X
                B += c[i]*Y
                C += b[i]*Z
            return [F(z.scaleb(6000)) for z in (A,B,C)]
    lo,hi = sums(ROUND_FLOOR),sums(ROUND_CEILING)
    A,B,C = lo
    a,b,c = hi
    assert all(0 < u <= v for u,v in zip(lo,hi))
    assert A>b and B>c
    def num(x,y,s,d): return (x*x+2*y*y)*(s*s+2*d*d)
    def den(x,y,s,d): return 2*(x*s+y*d)**2
    lower = (A-b,B-c,A+2*B,2*B+C)
    upper = (a-B,b-C,a+2*b,2*b+c)
    L = num(*lower)/den(*upper)
    H = num(*upper)/den(*lower)
    print("3-state graph: ratio between", L*10**8//1, "and", H*10**8//1+1, "in units of 10^-8")
    assert F(100320159,10**8)<L<=H<F(100320160,10**8)
    assert 2*n+4 == 4804


def test_deletion(q):
    """Independent FK enumeration for both one-step bounds and wired trees."""
    assert F(1) <= q <= 2

    def parallel(a, b):
        return (a+b+(q-2)*a*b)/(1+(q-1)*a*b)

    def iterate(j, t, m):
        a = (1+(q-1)*t*m)**j
        b = (1-t*m)**j
        return (a-b)/(a+(q-1)*b)

    def check_graph(V, E, x, y):
        rows = list(states(V, E, q))
        z = total(rows)
        T = tau(rows, x, y)
        inc = {i: b if a == x else a for i, (a,b,v) in enumerate(E)
               if x in (a,b)}
        credit = defaultdict(F)
        # states() enumerates the masks in integer order. Keeping the
        # original edge indices distinguishes parallel edges.
        for mask, (links, pi, wt) in enumerate(rows):
            away = partition(V, [(a,b) for a,b in links if x not in (a,b)])
            hits = [i for i,u in inc.items() if (mask >> i) & 1
                    and u in cluster(away, y)]
            assert bool(hits) == (x in cluster(pi,y))
            for i in hits:
                credit[i] += wt if len(hits) == 1 else wt/q
        additive = nonlinear = F(0)
        for i, u in inc.items():
            v = F(E[i][2])
            t = v/(q+v)
            H = list(states(V, E[:i]+E[i+1:], q))
            A = tau(H, x, y)
            B = tau(H, u, y)
            C = tau(H, x, u)
            D = expectation(H, lambda pi: {u,x} <= cluster(pi,y))
            assert A*B <= D <= C
            assert z/total(H) == 1+v/q*(1+(q-1)*C)
            assert T == (A+t*B+(q-2)*t*D)/(1+(q-1)*t*C)
            assert T <= parallel(A, t*B)
            avoid = sum(w for links, _, w in H if u in cluster(
                partition(V, [(a,b) for a,b in links if x not in (a,b)]),y))
            assert credit[i] == v*avoid/q
            additive += t*B/(1+(q-1)*t*C)
            nonlinear = parallel(nonlinear, t*B)
        assert T <= sum(credit.values())/z <= additive
        assert T <= nonlinear

    # Vary the root and the target in a weighted multigraph with cycles.
    V = range(4)
    E = [(0,1,1), (1,0,F(2,7)), (0,2,3), (1,2,2),
         (1,3,F(5,3)), (2,3,F(1,3)), (3,0,1)]
    for x,y in product(V, repeat=2):
        if x != y:
            check_graph(V,E,x,y)

    # Directly test the tree-side separator with unrestricted other side.
    left = [(0,1,2), (0,2,1), (1,3,3), (1,4,2), (2,5,1)]
    right = [(3,4,1), (4,5,2), (3,6,1), (4,6,F(1,2)), (5,6,1)]
    H = list(states(range(6),left,q))
    G = list(states(range(7),left+right,q))
    assert tau(G,0,6) <= sum(tau(H,0,i)*tau(G,i,6) for i in (3,4,5))

    # Radius-two extremizers, with unrestricted and restricted root degree.
    for d in (2,3):
        for j in (d,d+1):
            for t in (F(1,d+1),F(1,d),F(2,d+1)):
                if j == 4 and t != F(1,d):
                    continue
                v = q*t/(1-t)
                edges = [(0,i,v) for i in range(1,j+1)]
                edges += [(i,j+1,v) for i in range(1,j+1)]*d
                # Reduce one level first for the largest graphs to keep
                # enumeration below 2^13 states.
                if len(edges) > 13:
                    edges = edges[:j]+[(i,j+1,(1+v)**d-1)
                                       for i in range(1,j+1)]
                rows = list(states(range(j+2),edges,q))
                assert tau(rows,0,j+1) == iterate(j,t,iterate(d,t,F(1)))

    # Exact Taylor coefficients by polynomial long division and the
    # resulting critical leading constants (squared at q=2).
    for d in range(2,20):
        a = [F(comb(d,j),d**j)*(q-1)**j for j in range(4)]
        b = [F(comb(d,j),d**j)*(-1)**j for j in range(4)]
        den = [a[j]+(q-1)*b[j] for j in range(4)]
        coeff = []
        for j in range(4):
            coeff.append((a[j]-b[j]-sum(den[i]*coeff[j-i]
                                         for i in range(1,j+1)))/den[0])
        assert coeff[:2] == [0,1] and den[1] == 0
        assert coeff[2] == -(2-q)*(d-1)/(2*d)
        if q == 2:
            assert coeff[3] == -F(d*d-1,3*d*d)
            assert F(d+1,d)**2/(-2*coeff[3]) == F(3*(d+1),2*(d-1))
        else:
            assert F(d+1,d)/(-coeff[2]) == 2*(d+1)/((2-q)*(d-1))
    print(f"Credits, nonlinear insertion, tree extremizers and constants: q={q}")



def test_histogram():
    """Independent spin sums vs. the witness formulas on smaller cliques."""
    from math import factorial as fac
    for n in [1,2,3]:
        b=F(5,4)
        def site_count(hist):
            c=F(0)
            for i in range(n+1):
                for j in range(n-i+1):
                    p=(i,j,n-i-j)
                    exp=sum(comb(t,2)+t*d for t,d in zip(p,hist))
                    c+=b**exp/(fac(i)*fac(j)*fac(n-i-j))
            return fac(n)*c
        A,B,C=[site_count(t) for t in [(3,0,0),(2,1,0),(1,1,1)]]
        S,D,X,Y=A+2*B,2*B+C,A-B,B-C
        # Terminals 0,1 are x,y. Terminals 2,3 are u,v.
        edges=[]
        for side in range(2):
            inner=range(4+side*n,4+(side+1)*n)
            edges.extend(combinations(inner,2))
            edges.extend(product(inner,[side,2,3]))
        count=[0]*(len(edges)+1)
        xy=count.copy()
        xu=count.copy()
        for colors in product(range(3),repeat=4+2*n):
            t=sum(colors[a]==colors[c] for a,c in edges)
            count[t]+=1
            xy[t]+=int(colors[0]==colors[1])
            xu[t]+=int(colors[0]==colors[2])
        def value(poly):
            return sum(a*b**t for t,a in enumerate(poly))
        Z=value(count)
        assert Z==3*(S*S+2*D*D)
        assert (3*value(xy)/Z-1)/2==(X*X+2*Y*Y)/(S*S+2*D*D)
        assert (3*value(xu)/Z-1)/2==(X*S+Y*D)/(S*S+2*D*D)
    print("Independent spin sums reproduce the three-terminal formulas.")


def check_three_colors_integer():
    """Pure-integer unordered-orbit enclosure for G_2400 at q=3, v=1/872.

    Uses only exact integer arithmetic (SCALE = 2^112, TILT = 320), rounding
    down for lower bounds and up for upper bounds on positive factors.
    """
    from math import factorial as fac

    SCALE = 1 << 112
    TILT = 320

    def ceil_div(x, y):
        return (x + y - 1) // y

    def orbit_bounds(n, upper):
        div = ceil_div if upper else int.__floordiv__
        P, G = [SCALE], [SCALE]
        for _ in range(3 * n):
            P.append(div(P[-1] * 873, 872))
        for i in range(n):
            G.append(div(G[-1] * TILT * P[i], SCALE * (i + 1)))
        A = B = mass = terms = orbits = 0
        for i in range((n + 2) // 3, n + 1):
            for j in range((n - i + 1) // 2, min(n - i, i) + 1):
                k = n - i - j
                assert i >= j >= k >= 0
                m = 1 if i == k else (3 if i == j or j == k else 6)
                terms += m
                orbits += 1
                w = m * G[i] * G[j] * G[k]
                A += 2 * w * (P[3 * i] + P[3 * j] + P[3 * k])
                B += w * (P[2 * i + j] + P[2 * i + k] + P[2 * j + i]
                          + P[2 * j + k] + P[2 * k + i] + P[2 * k + j])
                mass += w
        assert terms == comb(n + 2, 2)
        return (A, B, 6 * mass * P[n]), orbits

    # Cross-check unordered-orbit bounds against direct spin sums for n=1..6.
    for n in range(1, 7):
        lo, _ = orbit_bounds(n, False)
        hi, _ = orbit_bounds(n, True)
        for idx, ends in enumerate([(0, 0, 0), (0, 0, 1), (0, 1, 2)]):
            total_w = F(0)
            for spins in product(range(3), repeat=n):
                eq = sum(a == c for r, a in enumerate(spins) for c in spins[:r])
                eq += sum(a == c for a in spins for c in ends)
                total_w += F(873, 872) ** eq
            scaled = total_w * (6 * SCALE ** 4 * TILT ** n) / fac(n)
            assert lo[idx] <= scaled <= hi[idx]

    (A, B, C), orbits_lo = orbit_bounds(2400, False)
    (a, b, c), orbits_hi = orbit_bounds(2400, True)
    assert orbits_lo == orbits_hi == 481201
    assert 0 < C <= c and B <= b and A <= a and A > b and B > c

    def poly(x, y, s, d):
        return (x * x + 2 * y * y) * (s * s + 2 * d * d), 2 * (x * s + y * d) ** 2

    n0, d0 = poly(A - b, B - c, A + 2 * B, 2 * B + C)
    n1, d1 = poly(a - B, b - C, a + 2 * b, 2 * b + c)
    assert 0 < n0 <= n1 and 0 < d0 <= d1
    units = 10 ** 20
    assert 100320159593247129548 * d1 < units * n0
    assert units * n1 < 100320159593247129549 * d0
    print("3-state graph (exact integer orbits): 1.00320159593247129548 < ratio < 1.00320159593247129549")


def main():
    test_histogram()
    check_three_colors()
    check_three_colors_integer()
    test_cycle()
    for q in map(F, [1, F(3,2), 2, F(5,2), 3, 9]):
        if q<=2: test_deletion(q)
        test_wiring(q)
        test_gluing(q)
        test_networks(q)
        if q >= 2:
            test_restricted(q)
        if q > 2:
            test_coloring(q)
        for k in range(1, 10):
            assert max(q**(j-1)/j for j in range(1,k+1)) == max(1,q**(k-1)/k)
            for p in [F(1, 1000), F(1, 11), F(2, 3)]:
                test_ideal(q, k, p)
    print("Gluing, restricted correlations, ideal terminal laws, network reduction, coloring and algebra pass.")
    print("PASS. Exact integer, exact rational, and directed decimal floating-point checks. Limits are proved in the paper.")


if __name__ == "__main__":
    main()
