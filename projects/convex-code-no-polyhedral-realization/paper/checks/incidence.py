"""Build the finite projective-incidence certificate from rational requests."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm


def norm(v):
    v = tuple(F(x) for x in v)
    if len(v) != 4 or not any(v):
        raise ValueError("expected a nonzero rational 4-vector")
    m = lcm(*(x.denominator for x in v))
    u = tuple(int(x * m) for x in v)
    k = gcd(*u) * (1 if next(x for x in u if x) > 0 else -1)
    return tuple(x // k for x in u)


def add(a, b, r=1, s=1):
    return tuple(r*x+s*y for x, y in zip(a, b))


def build(requests):
    """Return deterministic JSON-safe forms, pencils and intersection steps."""
    requests = [norm(v) for v in requests]
    e = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    total = (1, 1, 1, 1)
    points = set(e + [total])
    triples, meets = [], []
    for i, j in combinations(range(4), 2):
        p = add(e[i], e[j])
        points.add(p)
        triples.append((e[i], e[j], p))
    for j in (1, 2, 3):
        k, l = (x for x in (1, 2, 3) if x != j)
        triples.append((add(e[0], e[j]), add(e[k], e[l]), total))

    def meet(p, a, b, c, d):
        p = norm(p)
        if p not in points:
            if not {a, b, c, d} <= points:
                raise ValueError("intersection parent is not yet constructed")
            meets.append((p, a, b, c, d))
            triples.extend(((a, b, p), (c, d, p)))
            points.add(p)
        return p

    def plane(k, i, j):
        o, u, v = e[k], e[i], e[j]
        m = meet(add(u, v, 1, -1), u, v, add(o, u), add(o, v))
        return o, u, v, m

    @lru_cache(None)
    def integer(k, i, n):
        j = next(t for t in range(4) if t not in (k, i))
        o, u, v, m = plane(k, i, j)
        goal = norm(add(o, u, 1, n))
        if goal in points:
            return goal
        if n % 2:
            prev = n-1 if n > 0 else n+1
            x = integer(k, i, prev)
            xy = meet(add(add(o, u, 1, prev), v), x, v, add(o, v), u)
            return meet(goal, o, u, xy, m if n > 0 else add(u, v))
        x = integer(k, i, n//2)
        y = meet(add(o, v, 1, n//2), o, v, x, m)
        xy = meet(add(o, add(u, v), 1, n//2), x, v, y, u)
        return meet(goal, o, u, xy, m)

    def axis(k, i, r):
        n, m = r.numerator, r.denominator
        x = integer(k, i, n)
        if m == 1:
            return x
        j = next(t for t in range(4) if t not in (k, i))
        o, u, v, _ = plane(k, i, j)
        y = integer(k, j, m)
        z = meet(add(add(o, u, 1, n), v, 1, m), x, v, y, u)
        p = meet(add(add(o, u, 1, r), v), o, z, add(o, v), u)
        return meet(add(o, u, 1, r), p, v, o, u)

    def construct(p):
        if p in points:
            return
        k = next(i for i in range(4) if p[i])
        i, j, h = (i for i in range(4) if i != k)
        a, b, c = (F(p[t], p[k]) for t in (i, j, h))
        x, y, z = axis(k, i, a), axis(k, j, b), axis(k, h, c)
        if p in points:
            return
        o, u, v, _ = plane(k, i, j)
        xy = meet(add(o, add(u, v, a, b)), x, v, y, u)
        if p in points:
            return
        direction = meet(add(u, v, a, b), u, v, o, xy)
        meet(p, xy, e[h], z, direction)

    for p in requests:
        construct(p)
    pencils = []
    for a, b, c in triples:
        six = [a, b, c]
        for m in range(1, 5):
            u = norm(add(a, b, 1, m))
            if u not in six:
                six.append(u)
            if len(six) == 6:
                break
        pencils.append(six)
        points.update(six)
    return {"forms": [list(p) for p in sorted(points)],
            "pencils": [[list(p) for p in six] for six in pencils],
            "meets": [[list(p) for p in step] for step in meets]}
