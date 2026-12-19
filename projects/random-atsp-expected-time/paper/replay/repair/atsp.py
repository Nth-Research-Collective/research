"""Reference implementation for exact, integer-grid instances.

Pass a square matrix and a positive common base (e.g. 2**40). Values in
the array are the numerators of the costs. The result is an integer
numerator and a permutation of 0..n-1 giving the successor of each city.
Only off-diagonal entries are read as costs. No performance claim for
discrete random inputs or finite-precision continuous simulations.
"""
import heapq
from itertools import product, count
from math import isqrt

def assignment(cost, fixed, forbidden):
    """Hungarian shortest augmenting paths. None denotes infeasibility."""
    n = len(cost)
    u = [0] * (n + 1)
    v = [0] * (n + 1)
    matched = [0] * (n + 1)
    for start in range(1, n + 1):
        matched[0] = start
        used = [False] * (n + 1)
        sl = [None] * (n + 1)
        pred = [None] * (n + 1)
        j = 0
        while matched[j]:
            used[j] = True
            i = matched[j]
            best = None
            nxt = None
            for k in range(1, n + 1):
                if used[k]:
                    continue
                if fixed[i - 1] in (-1, k - 1) and (i - 1, k - 1) not in forbidden:
                    r = cost[i-1][k-1] - u[i] - v[k]
                    if sl[k] is None or r < sl[k]:
                        sl[k] = r
                        pred[k] = j
                if sl[k] is not None and (best is None or sl[k] < best):
                    best, nxt = sl[k], k
            if nxt is None:
                return None
            for k in range(n + 1):
                if used[k]:
                    u[matched[k]] += best
                    v[k] -= best
                elif sl[k] is not None:
                    sl[k] -= best
            j = nxt
        while j:
            parent = pred[j]
            matched[j] = matched[parent]
            j = parent
    p = [-1] * n
    for k in range(1, n + 1):
        p[matched[k] - 1] = k - 1
    return sum(cost[i][p[i]] for i in range(n)), tuple(p)

def cycles(p):
    seen = set()
    out = []
    for i in range(len(p)):
        if i in seen:
            continue
        z = []
        while i not in seen:
            z.append(i)
            seen.add(i)
            i = p[i]
        out.append(tuple(z))
    return out

def exact_atsp(raw, base=1, *, test_cutoff=None):
    n = len(raw)
    if n < 2 or any(len(r) != n for r in raw) or base <= 0:
        raise ValueError('provide a square matrix, n >= 2, and a positive base')
    cost = [list(row) for row in raw]
    for i, row in enumerate(cost):
        row[i] = next((2*x-base for j, x in enumerate(row)
                       if i != j and 2*x > base), base)
    L = (n-1).bit_length()
    ell = max(1, (L-1).bit_length())
    s = max(2, isqrt(n) // (L*L*ell))
    if test_cutoff is not None:
        if not (2 <= test_cutoff <= n):
            raise ValueError('test cutoff must be between 2 and n')
        s = test_cutoff
    fixed = (-1,)*n
    _, root = assignment(cost, fixed, frozenset())
    short = [c for c in cycles(root) if len(c) < s]
    queue = []
    ids = count()
    def insert(fix, ban):
        q = assignment(cost, fix, ban)
        if q is not None:
            value, p = q
            heapq.heappush(queue, (value, next(ids), p, fix, ban))
    for chosen in product(*short):
        insert(fixed, frozenset((i, root[i]) for i in chosen))
    while queue:
        value, serial, p, fix, ban = heapq.heappop(queue)
        if len(cycles(p)) == 1:
            return value, p
        prefix = list(fix)
        for i, j in enumerate(p):
            if prefix[i] == -1:
                insert(tuple(prefix), ban | {(i, j)})
                prefix[i] = j
    raise AssertionError('the full directed graph must contain a tour')
