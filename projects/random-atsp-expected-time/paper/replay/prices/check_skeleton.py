"""Deterministic replay of the exposed-cycle argument.

Rows and columns are numbered independently so pin i has coordinates
(i,i), and terminal assignment is the identity. The assignments at
other levels can be arbitrary permutations avoiding their own pin.
No optimality, randomness of prices or shortest-cycle property is used.
Run with Python 3, with assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("run without -O")
rng = Random(124783)
count = Counter()


def orbit(P, v):
    seq = [v]
    while P[seq[-1]] != v:
        seq.append(P[seq[-1]])
    return seq


def cycles(P):
    todo = set(P)
    out = []
    while todo:
        C = orbit(P, min(todo))
        out.append(C)
        todo.difference_update(C)
    return out


def inverse(D):
    R = {x: y for y, x in D.items()}
    assert len(R) == len(D)
    return R


def all_histories(M, qend, exhaustive):
    """Yield the entire wiring sequence for every available length vector."""
    d = len(M)-1
    Q = [None]*d + [qend]
    calls = [None]*d

    def grow(i):
        if i < 0:
            yield Q, calls
            return
        C = []
        col = M[i][i]
        child = Q[i+1]
        while col != i:
            C.append(col)
            col = M[i][child[col]]
            assert len(C) <= len(child)
        assert C
        if exhaustive:
            sizes = range(1, len(C)+1)
        else:
            sizes = [rng.choice((1, len(C), rng.randint(1, len(C)),
                                 min(2, len(C)), min(3, len(C))))]
        for size in sizes:
            cols = C[:size]
            c = cols[-1]
            Q[i] = dict(child)
            Q[i][i], Q[i][c] = child[c], i
            calls[i] = cols
            yield from grow(i-1)
    yield from grow(d-1)


def exercise(M, Q, calls, exhaustive):
    count['histories'] += 1
    d = len(calls)
    n = len(M[0])
    P = [{x: q[m[x]] for x in m} for m, q in zip(M, Q)]
    groups = [cycles(p) for p in P]
    H = [{x for x in M[i+1] if M[i][x] != M[i+1][x]} for i in range(d)]
    E = set(range(d)).union(*H)
    O = set(M[0])-E
    # Terminal identity makes kappa(x)=x. Nonordinary rows and columns
    # need not have the same owners at different levels.
    assert all(m[x] == x for x in O for m in M)
    assert all(inverse(M[i])[i] in H[i] for i in range(d))
    free = {x for C in groups[-1] if O.issuperset(C) for x in C}
    for p, group in zip(P, groups):
        assert {x for C in group if O.issuperset(C) for x in C} == free
        assert all(p[x] == P[-1][x] for x in free)
    count['histories with free cycles'] += bool(free)

    # Inverse replay using the full wiring sequence only as an oracle.
    exposed = set()
    seen = set()
    planted = []
    good = set()
    restored = set()
    j = 0

    def trace(cols, qi, start, m):
        nonlocal exposed, seen
        row = start
        assert start in E
        events = []
        for col in cols:
            assert col == m[row]
            y = qi[col]
            fresh = col not in exposed
            assert fresh == (y not in seen)
            assert col not in O or col in seen
            if events and events[-1][0] and row in O:
                assert fresh
            exposed.add(col)
            seen.add(y)
            events.append((fresh, y))
            row = y
        assert seen.isdisjoint(free)
        return events

    for i in reversed(range(d)):
        cols = calls[i]
        child = Q[i+1]
        assert set(child[c] for c in exposed) == seen
        assert cols[0] in E
        if any(i in h for h in H[:i]):
            restored.add(i)
        events = trace(cols, child, i, M[i])
        hits = sum(f and x in E for f, x in events)
        j += hits
        if i not in restored and events[0][0] and not hits:
            good.add(i)
            assert all(f and x in O for f, x in events)
        assert orbit(P[i], i) == [i]+[x for _, x in events[:-1]]
        assert Q[i][i] not in orbit(P[i], i)
        assert Q[i][cols[-1]] == i and Q[i][i] == child[cols[-1]]
        assert all(Q[i][c] == child[c] for c in child if c != cols[-1])
        exposed.add(i)
        seen.add(i)
        assert {Q[i][c] for c in exposed} == seen
        assert (exposed & O) <= seen
        planted.append((i, events))
    planted.reverse()
    count['plants'] += d
    count['restored pin rows'] += len(restored)
    count['good plants'] += len(good)
    bad = d-len(good)
    # An unmodified good cycle is tested in every earlier state, not
    # only in the immediate parent. Also test the stronger no-loss claim.
    cut = {l for l in good if any(calls[k][-1] in calls[l] for k in range(l))}
    assert len(cut) <= bad
    lost = set()
    for l in good:
        C = orbit(P[l], l)
        for i in range(l):
            count['earlier comparisons'] += 1
            if orbit(P[i], l) != C:
                lost.add(l)
        for k in range(l):
            assert all(M[k][x] == M[k+1][x] for x in C)
    assert lost <= cut
    assert not lost and not cut
    # The auxiliary traces must still be consistent under transport to
    # every state, including states where an insertion has been undone.
    pred = [inverse(p) for p in P]
    rewired = {cols[-1] for cols in calls}

    def check_table(extra):
        count['tables'] += 1
        unknown = set(M[0])-exposed
        unseen = set(M[0])-seen
        for m, q in zip(M, Q):
            assert set(m)-exposed == unknown
            assert set(m)-seen == unseen
            assert {q[c] for c in unknown} == unseen
            assert all(q[c] == Q[-1][c] for c in unknown)
        assert (exposed & O) <= seen and seen.isdisjoint(free)
        jp = sum(f and x in E for events in extra for f, x in events[:-1])
        D = bad+j+len(extra)+jp
        table_events = [es for i, es in planted]+extra
        nf = sum(not f and (k == 0 or es[k-1][0])
                 for es in table_events for k, (f, x) in enumerate(es))
        assert nf <= D
        active = {l for l in good if planted[l][1][-1][1] in exposed}
        assert len(active) <= nf
        untouched = good-cut-active
        count['tables with activated endpoints'] += bool(active)
        if active-cut:
            count['activated but persistent good plants'] += len(active-cut)
        excluded = set()
        for l in untouched:
            chain = [x for f, x in planted[l][1]]
            excluded.update(chain)
            excluded.add(l)
            assert chain[-1] not in exposed
            for i in range(l+1, d+1):
                assert all(P[i][x] == y for x,y in zip(chain,chain[1:]))
                count['post-selection chain checks'] += 1

        # Split at every column ever rewired and form one common list.
        pieces = []
        for events in ([es for i, es in planted if i not in untouched]+extra):
            last = None
            for f, x in events:
                if f and x in O:
                    if last is None or last in rewired:
                        pieces.append([])
                    pieces[-1].append(x)
                    last = x
                else:
                    last = None
        for part in pieces:
            assert all(p[x] == y for x,y in zip(part,part[1:]) for p in P)
        pieces.extend([[x] for x in (seen & E)-excluded])
        ids = {x: k for k, part in enumerate(pieces) for x in part}
        assert len(ids) == sum(map(len, pieces))
        assert set(ids) == seen-excluded
        assert len(pieces) <= 7*D
        for i, group in enumerate(groups):
            for C in group:
                if not all(M[i][x] in exposed for x in C):
                    continue
                assert not free.intersection(C)
                if any(x in good and i <= x for x in C):
                    continue
                count['unplanned closed cycles'] += 1
                assert excluded.isdisjoint(C)
                which = {ids[x] for x in C}
                assert sum(len(pieces[x]) for x in which) == len(C)
                assert 7*D*max(len(pieces[x]) for x in which) >= len(C)
                if len(which) > 1:
                    count['multi-piece cycles'] += 1

    def extend(extra):
        nonlocal exposed, seen
        check_table(extra)
        choices = []
        for i, group in enumerate(groups):
            for C in group:
                if not all(M[i][x] in exposed for x in C):
                    choices.extend((i, v, len(C)) for v in C if v in E)
        if not exhaustive and choices:
            # Alternate selection on exposed and fresh starting rows.
            pool = [c for c in choices if c[1] in seen] if rng.randrange(2) else []
            choices = [rng.choice(pool or choices)]
        for i, v, t in choices:
            old_cols, old_rows = exposed.copy(), seen.copy()
            z, a = v, 0
            while z in seen:
                z = pred[i][z]
                a += 1
                assert a < t
            assert z in E
            count['auxiliary traces'] += 1
            count['backward nonempty suffix'] += a > 0
            cols = []
            u = v
            for _ in range(t-a):
                cols.append(M[i][u])
                u = P[i][u]
            assert u == z
            events = trace(cols, Q[i], v, M[i])
            assert events[-1] == (True, z)
            assert len(exposed) > len(old_cols)
            assert all(M[i][x] in exposed for x in orbit(P[i],v))
            extend(extra + [events])
            exposed, seen = old_cols, old_rows

    extend([])


def exact_small(n, d):
    # Independent numbering of pin rows and columns and one common
    # permutation of terminal rows/columns allow this symmetry reduction.
    lists = []
    for i in range(d):
        rows = range(i, n)
        lists.append([dict(zip(rows,m)) for m in permutations(rows)
                      if m[0] != i and (i or m[0] <= d)])
    left = range(d, n)
    for M0 in product(*lists):
        M = list(M0)+[dict(zip(left,left))]
        for cols in permutations(left):
            terminal = dict(zip(left, cols))
            for Q, calls in all_histories(M, terminal, True):
                exercise(M, Q, calls, True)


def stress(n, d):
    # Sparse and dense changes, including repeated holders, and forced
    # lengths biased towards both one and the longest available trace.
    M = [None]*d + [{i:i for i in range(d,n)}]
    for i in reversed(range(d)):
        m = M[i+1].copy()
        options = list(m)
        if rng.randrange(2):
            options = list(range(d, n))
        k = min(len(options), rng.choice((1,1,1,2,3,max(1,n//10))))
        seq = [i]+rng.sample(options,k)
        prev = dict(m)
        prev[i] = i
        for row, holder in zip(seq, seq[1:]+[i]):
            m[row] = prev[holder]
        M[i] = m
    left = list(range(d, n))
    images = left.copy()
    rng.shuffle(images)
    for Q, calls in all_histories(M, dict(zip(left, images)), False):
        exercise(M, Q, calls, False)


def closure_bound(n):
    # Every partial ordinary permutation table on n labels (here E is
    # all labels); by symmetry fix the starting vertex to be 0.
    # Check that the forced-last-draw weight summed over full completions
    # is at most one for each specified first-return length.
    U = set(range(n))
    for size in range(n):
        for dom in combinations(range(n), size):
            for ran in permutations(range(n), size):
                table = dict(zip(dom, ran))
                inv = inverse(table)
                z, a = 0, 0
                while z in inv:
                    z = inv[z]
                    a += 1
                    if not z:
                        break
                if z in inv:
                    continue
                free_cols = sorted(U-set(dom))
                total = 0
                charges = Counter()
                for order in permutations(U-set(ran)):
                    p = dict(table)
                    p.update(zip(free_cols, order))
                    C = orbit(p, 0)
                    t = len(C)
                    assert t > a and p[C[t-a-1]] == z
                    assert C[t-a-1] not in table
                    N = len(free_cols)-sum(x not in table for x in C[:t-a-1])
                    assert N >= 1
                    charges[t] += N
                    total += 1
                assert max(charges.values()) <= total
                count['partial closure tables'] += 1
                count['weighted closure completions'] += total


if __name__ == '__main__':
    for n in range(2,6):
        closure_bound(n)
        for d in range(1, n if n < 5 else 3):
            exact_small(n, d)
    count['exhaustive histories'] = count['histories']
    for _ in range(1000):
        n = rng.randint(6, 80)
        stress(n, rng.randint(1,min(n-2, 10)))
    assert all(count[k] for k in ('restored pin rows', 'earlier comparisons',
                                 'post-selection chain checks',
                                 'unplanned closed cycles', 'multi-piece cycles',
                                 'backward nonempty suffix',
                                 'tables with activated endpoints',
                                 'histories with free cycles'))
    print('Skeleton replay passed (finite cases only).')
    for k, v in sorted(count.items()):
        print(f'  {k}: {v}')
