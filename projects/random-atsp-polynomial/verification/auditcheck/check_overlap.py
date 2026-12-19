#!/usr/bin/env python3
"""Finite exact checks for conditioning, private intervals and overlap.

No simulation. All probabilities below are ratios of labelled permutations.
Sample sizes deliberately keep every prescribed private randomization tractable.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import factorial, comb, prod
from typing import NamedTuple


def perm(m, *cycles):
    p = list(range(m))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    assert sorted(p) == list(range(m))
    return tuple(p)


def cycles(p):
    used = set()
    for x in range(len(p)):
        if x in used:
            continue
        a = []
        while x not in used:
            a.append(x)
            used.add(x)
            x = p[x]
        assert x == a[0]
        yield tuple(a)


def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    r = list(p)
    for x, y in enumerate(p):
        r[y] = x
    return tuple(r)


def tour(p):
    i = p[0]
    t = 1
    while i:
        t += 1
        i = p[i]
    return int(t == len(p))


def type_of(p):
    return tuple(sorted(len(c) for c in cycles(p)))


def prescribe(omega, f):
    p = {}
    for c in omega:
        for j, (x, bit) in enumerate(c):
            y = f[x] if bit else x
            assert y not in p
            p[y] = c[(j+1) % len(c)][0]
    assert len(set(p.values())) == len(p)
    return p


def list_vertices(obs):
    return [x for c in obs for x, _ in c]


def regular(obs, f):
    rows = list_vertices(obs)
    return (len(set(rows)) == len(rows)
            and not set(rows).intersection(f[x] for x in rows))


def observed(q, f):
    """All colored cycles of lengths 1 and 2. Quotient by rotation only."""
    for x in f:
        if q[f[x]] == x:
            yield ((x, 1),)
        for bx, z in ((0, x), (1, f[x])):
            y = q[z]
            if x < y and y in f:
                if bx and q[y] == x:
                    yield ((x, bx), (y, 0))
                if q[f[y]] == x:
                    yield ((x, bx), (y, 1))


def matches(p, c, f):
    return all(p[x] == (f[x] if bit else x) for x, bit in c)


def sample_space(ctype, arrows):
    """Exhaust the prescribed class, with either one cycle or two equal cycles."""
    m = sum(ctype)
    if len(ctype) == 1:
        # Every permitted full cycle corresponds to a cycle of forced paths.
        starts = sorted(set(range(m)) - set(arrows.values()))
        paths = []
        for x in starts:
            path = [x]
            while path[-1] in arrows:
                path.append(arrows[path[-1]])
            paths.append(path)
        assert sum(map(len, paths)) == m
        for tail in permutations(paths[1:]):
            p = [*range(m)]
            for x, y in arrows.items():
                p[x] = y
            pos = paths[0][-1]
            for path in tail:
                p[pos] = path[0]
                pos = path[-1]
            p[pos] = paths[0][0]
            yield tuple(p)
    else:
        a, b = ctype
        assert a == b
        # Without using contraction, enumerate every permutation of the type.
        # Put 0 first on its own cycle, and the least remaining label first
        # on the other. This avoids cyclic and equal-length duplicates.
        for tail in permutations(range(1, m), a-1):
            r = sorted(set(range(1, m))-set(tail))
            for other in permutations(r[1:]):
                p = perm(m, (0,)+tail, (r[0],)+other)
                if all(p[x] == y for x, y in arrows.items()):
                    yield p


class Case(NamedTuple):
    name: str
    ctype: tuple
    first: tuple
    second: tuple
    extra_successors: tuple
    omega: tuple


CASES = (
    Case("shared-marker", (9,), ((0,1,2,3,4),), ((0,1,2,5,6),),
         ((7,8),(8,7)), (((7,1),),)),
    Case("two-equal", (5,5), ((0,1,2,3,4,5),), ((0,1,2,3,6,7),),
         ((8,9),(9,8)), (((8,1),),)),
    Case("split-intervals", (11,), ((0,1,2,3,4,5,6),), ((0,1,2,7,8,9,10),),
         (), (((4,1),(8,1)),)),
    Case("straight-step", (11,), ((0,1,2,3,4,5,6),), ((0,1,2,7,8,9,10),),
         (), (((0,0),(4,1)),)),
    Case("two-components", (10,), ((0,1),(2,3,4,5)), ((0,1),(6,7,8,9)),
         (), (((2,1),(6,1)),)),
)


def successor(case, pair):
    f = dict(case.extra_successors)
    for x in range(sum(case.ctype)):
        moves = {s[x] for s in pair if s[x] != x}
        if len(moves) == 1:
            y = moves.pop()
            if y not in f.values():
                f[x] = y
    assert len(set(f.values())) == len(f)
    assert all(x != y and all(s[x] in (x, y) for s in pair)
               for x, y in f.items())
    return f


def factor(s, other, protected):
    """Retain all private intervals, even singletons, to test exact identities."""
    m = len(s)
    d = {x for x in range(m) if s[x] != x and other[x] == x} - protected
    markers = {x for x in range(m) if x not in d and s[x] in d}
    h = sorted(d | markers)
    beta = list(range(m))
    for x in markers:
        end = x
        while s[end] in d:
            beta[end] = s[end]
            end = s[end]
        beta[end] = x
    for circle in cycles(s):
        if set(circle) <= d:
            for x in circle:
                beta[x] = s[x]
    assert sorted(beta) == list(range(m))
    assert {x for x in range(m) if x != beta[x]} == set(h)
    xi = compose(s, inverse(beta))
    assert all(xi[x] == x for x in d) and compose(xi, beta) == s
    assert d and all(beta[x] in d for x in markers)
    variants = []
    for image in permutations(sorted(d)):
        g = list(range(m))
        for x,y in zip(sorted(d), image):
            g[x] = y
        assert all(x == g[x] for x in protected)
        assert compose(g, other) == compose(other, g)
        b = compose(g, compose(beta, inverse(g)))
        z = compose(xi, b)
        assert z == compose(g, compose(s, inverse(g)))
        variants.append((z, tuple(h.index(b[x]) for x in h)))
    return xi, tuple(h), tuple(variants), len(markers)


def projection(p, h):
    # This version follows complete cycles and rejects any that miss h.
    t = []
    for c in cycles(p):
        kept = [h.index(x) for x in c if x in h]
        if not kept:
            return None
        t.append(kept)
    return perm(len(h), *t)


def successes(q, data):
    """Count randomized successes two ways at the fixed q."""
    xi, h, variants, _ = data
    a = projection(compose(q, xi), h)
    total = 0
    for z, b in variants:
        full = tour(compose(q, z))
        compressed = 0 if a is None else tour(compose(a, b))
        assert full == compressed
        total += full
    return total


def mobius_weights(hist, index):
    """Exact zero-additional count, using alternating binomial moments."""
    moments = [sum(weights[index] * comb(k,j)
                   for k, weights in hist.items() if k >= j)
               for j in range(max(hist)+1)]
    return sum((-1)**j * v for j, v in enumerate(moments))


def check_case(case):
    m = sum(case.ctype)
    i = perm(m, *case.first)
    j = perm(m, *case.second)
    f = successor(case, (i,j))
    omega = frozenset(case.omega)
    assert regular(omega, f)
    assert all(not matches(s,c,f) for s in (i,j) for c in omega)
    arrows = prescribe(omega,f)
    protected = set(arrows) | set(arrows.values())
    fi, fj = factor(i,j,protected), factor(j,i,protected)
    ni, nj = len(fi[2]), len(fj[2])
    hist = {}
    full_counts = [0]*7
    exact_counts = [0]*7
    nr = 0
    for q in sample_space(case.ctype, arrows):
        assert type_of(q) == case.ctype
        obs = frozenset(observed(q,f))
        assert omega <= obs
        regular_list = regular(obs,f)
        nr += int(not regular_list)
        if not regular_list:
            assert set(list_vertices(obs))-set(list_vertices(omega))
        x = tour(compose(q,i))
        y = tour(compose(q,j))
        assert not (x and any(matches(i,c,f) for c in obs))
        assert not (y and any(matches(j,c,f) for c in obs))
        a, b = successes(q,fi), successes(q,fj)
        # Independent conjugators give the product of the success counts.
        vals = (1, x, y, x*y, a, b, a*b)
        diff = len(obs-omega)
        local = hist.setdefault(diff, [0]*7)
        for k,v in enumerate(vals):
            full_counts[k] += v
            local[k] += v
            if obs == omega:
                exact_counts[k] += v

    n, x, y, xy, a, b, ab = full_counts
    if len(case.ctype) == 1:
        assert n == factorial(m-len(arrows)-1)
    else:
        # A single arrow between distinct labels, conditional on no fixed points.
        assert len(arrows) == 1
        d = case.ctype[0]
        assert n == factorial(m)//(2*d*d*(m-1))
    assert x*ni == a and y*nj == b and xy*ni*nj == ab
    assert xy and exact_counts[0] and nr
    for idx in range(4):
        assert exact_counts[idx] == mobius_weights(hist, idx)
    e, _, _, pair, _, _, early = exact_counts
    valid = F(pair,e)
    invalid = F(early,e*ni*nj)
    print(f"{case.name}  B={tuple(full_counts[:4])}  C={tuple(exact_counts[:4])}"
          f"  nonregular={nr}  conjugators=({ni},{nj})"
          f"  exact_pair={valid}  early_randomization={invalid}")
    return n, n*(ni+nj), valid != invalid


def all_observations():
    """Check inversion on *all* observations of the 9-cycle example."""
    case = CASES[0]
    m = 9
    s,t = (perm(m,*cs) for cs in (case.first,case.second))
    f = successor(case,(s,t))
    exact = defaultdict(Counter)
    for q in sample_space(case.ctype, {}):
        obs = frozenset(observed(q,f))
        x, y = tour(compose(q,s)), tour(compose(q,t))
        exact[obs].update({0:1, 1:x, 2:y, 3:x*y})

    # Zeta transform C -> B on the finite family of all observed lists.
    bcounts = defaultdict(Counter)
    for group, counts in exact.items():
        for k in range(len(group)+1):
            for subset in combinations(group,k):
                bcounts[frozenset(subset)].update(counts)
    # Independently count the underlying completions of the partial map.
    # Repeated prescriptions on overlapping lists are allowed.
    for obs,counts in bcounts.items():
        arrows = {}
        for c in obs:
            for i,(x,bit) in enumerate(c):
                src = f[x] if bit else x
                dst = c[(i+1)%len(c)][0]
                assert arrows.setdefault(src,dst) == dst
        assert len(arrows) == len(set(list_vertices(obs)))
        assert counts[0] == (factorial(m-len(arrows)-1) if len(arrows)<m else 1)
        for v,trial in enumerate((s,t),start=1):
            # A cycle in the forced part of Q trial arises on a regular
            # list exactly when a trial matches some entire colored cycle.
            if not regular(obs,f):
                continue
            forced = {x:arrows[trial[x]] for x in range(m) if trial[x] in arrows}
            trapped = False
            for x in forced:
                path = set()
                while x in forced and x not in path:
                    path.add(x)
                    x = forced[x]
                trapped |= x in path
            assert trapped == any(matches(trial,c,f) for c in obs)
            if trapped:
                assert counts[v] == counts[3] == 0

    # Invert all four weights simultaneously, including nonregular
    # enlargements. Test the deliberate shortcut of dropping these terms.
    recovered, dropped = defaultdict(Counter), defaultdict(Counter)
    for obs, weights in bcounts.items():
        reg = regular(obs, f)
        for k in range(len(obs)+1):
            sign = (-1)**(len(obs)-k)
            for subset in combinations(obs,k):
                sub = frozenset(subset)
                for key,total in weights.items():
                    recovered[sub][key] += sign*total
                    if reg:
                        dropped[sub][key] += sign*total
    defective = 0
    regcount = 0
    for group in bcounts:
        expected = exact.get(group, {})
        assert all(recovered[group][i] == expected.get(i,0) for i in range(4))
        if regular(group,f):
            regcount += 1
            defective += (dropped[group][3] != expected.get(3,0))
    assert defective
    print(f"all_9_cycles={factorial(8)}  exact_lists={len(exact)}  "
          f"prescribed_lists={len(bcounts)}  regular={regcount}  "
          f"wrong_joint_if_irregular_terms_dropped={defective}")


def check_coefficients():
    """Exhaust words in the two private, common and untouched categories.

    Use ordered tuples and divide by j for the mean. This checks the limiting
    coefficients with replacement, including repetitions of category names.
    """
    total = 0
    for aa, ab, cc, uu in [(2,2,3,2),(3,2,4,1),(5,1,2,0),(1,3,0,3)]:
        p = (aa, ab, cc, uu)
        m = sum(p)
        a,b,c,u = (F(x,m) for x in p)
        # Logarithmic series turn the infinite sums into these ratios.
        overlap = (1-u) / (1-c-u)
        joint_avoid = (a/(a+c)) * (b/(b+c)) * overlap
        assert joint_avoid / (a*b) == overlap / ((a+c)*(b+c))
        for j in range(1,8):
            sums = [0]*7
            for word in product(range(4), repeat=j):
                vals = set(word)
                mass = prod(p[q] for q in word)
                # 0 and 1 are the respective private categories, 2 is shared.
                first = 0 in vals or 2 in vals
                second = 1 in vals or 2 in vals
                shared = first and second and not vals.intersection({0,1})
                missed_i = first and 0 not in vals
                missed_j = second and 1 not in vals
                common_miss = missed_i and missed_j
                for t, v in enumerate((first,second,shared,missed_i,missed_j,
                                       common_miss,missed_i or missed_j)):
                    sums[t] += mass * v
                total += 1
            observed_means = tuple(F(x,j*m**j) for x in sums)
            common = ((c+u)**j-u**j)/j
            mi = ((1-a)**j-(1-a-c)**j)/j
            mj = ((1-b)**j-(1-b-c)**j)/j
            predicted = ((1-(1-a-c)**j)/j, (1-(1-b-c)**j)/j,
                         common, mi, mj, common, mi+mj-common)
            assert observed_means == predicted
            # Conditioning subtracts the shared term once, not twice.
            assert observed_means[2] == observed_means[5]
    print(f"category_words={total}  weights=4  lengths=1..7")
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    cases = [check_case(c) for c in CASES]
    assert any(z[2] for z in cases)
    all_observations()
    check_coefficients()
    print(f"five_case_labelled_permutations={sum(z[0] for z in cases)}  "
          f"full_vs_projected={sum(z[1] for z in cases)}  "
          f"early_randomization_counterexamples={sum(z[2] for z in cases)}")
    print("PASS  exact finite identities only")


if __name__ == "__main__":
    main()
