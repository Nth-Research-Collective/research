"""Reference implementation for exact, integer-grid instances.

Pass a square matrix and a positive common base (e.g. 2**40). Values in
the array are the numerators of the costs. The result is an integer
numerator and a permutation of 0..n-1 giving the successor of each city.
Only off-diagonal entries are read as costs. No performance claim for
discrete random inputs or finite-precision continuous simulations.
"""
import heapq
from itertools import count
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

def parameters(n):
    """Compute (L, ell, s0, s1) exactly, with ell at least 1."""
    if n < 2:
        raise ValueError('n must be at least 2')
    L = (n - 1).bit_length()
    ell = max(1, (L - 1).bit_length())
    s0 = max(2, isqrt(n) // L**12)
    # x <= sqrt(n) / L**(123/100) iff x**100 * L**123 <= n**50.
    lo, hi = 0, isqrt(n) + 1
    lhs_factor, rhs = L**123, n**50
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**100 * lhs_factor <= rhs:
            lo = mid
        else:
            hi = mid
    return L, ell, s0, max(2, lo)


def make_clauses(p, least, stop, excluded=frozenset()):
    """Each clause requires the omission of at least one displayed arc."""
    chosen = [z for z in cycles(p)
              if least <= len(z) < stop and excluded.isdisjoint(z)]
    chosen.sort(key=lambda z: (len(z), min(z)))
    return tuple(tuple((i, p[i]) for i in z) for z in chosen)


def _search(cost, clauses, *, phase_one):
    """Best-first clause branching, then assignment ranking in phase two."""
    n = len(cost)
    queue = []
    ids = count()

    def insert(fix, ban, ranked):
        result = assignment(cost, fix, ban)
        if result is not None:
            value, p = result
            heapq.heappush(queue, (value, next(ids), p, fix, ban, ranked))

    insert((-1,) * n, frozenset(), False)
    while queue:
        value, _, p, fix, ban, ranked = heapq.heappop(queue)
        if not ranked:
            violated = next((clause for clause in clauses
                             if all(p[i] == j for i, j in clause)), None)
            if violated is not None:
                for arc in violated:
                    insert(fix, ban | {arc}, False)
                continue
            if phase_one:
                return value, p

        if len(cycles(p)) == 1:
            return value, p

        # On entering this loop, this entire subtree switches permanently
        # to ranked enumeration. Split by the first row of disagreement.
        prefix = list(fix)
        for i, j in enumerate(p):
            if prefix[i] == -1:
                insert(tuple(prefix), ban | {(i, j)}, True)
                prefix[i] = j

    raise AssertionError('a full directed graph on n >= 2 must contain a tour')


def prepare(raw, base=1, *, test_cutoffs=None):
    """Return costs, first clauses, first optimum, and additional clauses.

    A pair (s0, s1) can override the thresholds to test both phases on
    small matrices. The default uses the stated asymptotic cutoffs.
    """
    n = len(raw)
    if n < 2 or any(len(row) != n for row in raw) or base <= 0:
        raise ValueError('provide a square matrix, n >= 2, and a positive base')
    cost = [list(row) for row in raw]
    for i, row in enumerate(cost):
        row[i] = next((2*x-base for j, x in enumerate(row)
                       if i != j and 2*x > base), base)

    _, _, s0, s1 = parameters(n)
    if test_cutoffs is not None:
        s0, s1 = test_cutoffs
        if not (isinstance(s0, int) and isinstance(s1, int) and
                2 <= s0 <= s1 <= n):
            raise ValueError('test cutoffs require integers 2 <= s0 <= s1 <= n')
    _, root = assignment(cost, (-1,) * n, frozenset())
    first = make_clauses(root, 1, s0)
    U = frozenset(i for clause in first for i, _ in clause)
    first_opt = _search(cost, first, phase_one=True)
    second = make_clauses(first_opt[1], s0, s1, U)
    return cost, first, first_opt, second


def exact_atsp(raw, base=1, *, test_cutoffs=None):
    """Return (exact tour numerator, successor permutation)."""
    cost, first, _, second = prepare(raw, base, test_cutoffs=test_cutoffs)
    # Restart at the unrestricted assignment, with both lists of clauses.
    return _search(cost, first + second, phase_one=False)
