"""Independent exact verifier for projective incidence certificates.

The affine chart is g.P = g[3], with an open cube in P[:3].
This checks finite pencil consequences, not the full code or the convexity proof.
"""

from fractions import Fraction as Q
from functools import cmp_to_key, lru_cache
from itertools import combinations, product
from math import gcd, lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vector(value):
    require(isinstance(value, (list, tuple)) and len(value) == 4, "bad vector")
    require(all(type(x) is int for x in value), "form is not integral")
    v = tuple(value)
    require(any(v) and gcd(*v) == 1 and next(x for x in v if x) > 0,
            "form is not canonical primitive")
    return v


def wedge(a, b):
    w = tuple(a[i]*b[j] - a[j]*b[i] for i, j in combinations(range(4), 2))
    require(any(w), "coincident line points")
    g = gcd(*w) * (1 if next(x for x in w if x) > 0 else -1)
    return tuple(x//g for x in w)


def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def sign(x):
    return (x > 0) - (x < 0)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def in_span(a, b, c):
    return all(det3([a[i] for i in t], [b[i] for i in t],
                    [c[i] for i in t]) == 0
               for t in combinations(range(4), 3))


def request_vector(v):
    require(len(v) == 4, "bad request")
    v = tuple(Q(x) for x in v)
    require(any(v), "zero request")
    return v


def canonical_request(v):
    v = request_vector(v)
    denominator = lcm(*(x.denominator for x in v))
    integers = tuple(int(x*denominator) for x in v)
    divisor = gcd(*integers) * sign(next(x for x in integers if x))
    return tuple(x//divisor for x in integers)


def same_point(a, b):
    return all(a[i]*b[j] == a[j]*b[i] for i, j in combinations(range(4), 2))


def angle_cmp(a, b):
    def half(v):
        return 0 if v[1] > 0 or (v[1] == 0 and v[0] > 0) else 1
    ha, hb = half(a), half(b)
    if ha != hb:
        return ha-hb
    cross = a[0]*b[1]-a[1]*b[0]
    return -sign(cross)


@lru_cache(maxsize=None)
def finite_checks(chambers, rays):
    """Check the triangle-edge and endpoint-block sign claims by enumeration."""
    for j in range(12):
        start, end = chambers[j], chambers[(j+4) % 12]
        common = [i for i in range(6) if start[i] == end[i]]
        require(len(common) == 2, "triangle common labels")
        observed = {k for k in range(12)
                    if all(chambers[k][i] == start[i] for i in common)}
        require(observed == {(j+k) % 12 for k in range(5)}, "triangle chambers")
        observed = {k for k in range(12)
                    if all(rays[k][i] == start[i] for i in common)}
        require(observed == {(j+k) % 12 for k in range(4)}, "triangle rays")
        for size in (1, 2, 3):
            block = [(j+k) % 12 for k in range(size)]
            before, after = rays[(j-1) % 12], rays[(j+size) % 12]
            indices = {rays[t].index(0) for t in block}
            require(len(indices) == size, "repeated line in endpoint block")
            outside = set(range(6)) - indices
            ends = {before.index(0), after.index(0)}
            require(len(ends) == 2 and ends <= outside, "block boundaries")
            for t in block:
                middle = rays[t]
                i = middle.index(0)
                require(before[i]*after[i] == -1, "block opposite signs")
                require(any(before[r] == middle[r] == after[r] != 0
                            for r in outside-ends), "block common outside label")
    four_sets = list(combinations(range(6), 4))
    require(all(len(set(a) & set(b)) >= 2
                for a, b in combinations(four_sets, 2)), "four-line intersection")


def check_pencil(six, chart, radius):
    require(len(six) == 6 and len(set(six)) == 6, "pencil needs six distinct forms")
    a, b = six[:2]
    span = wedge(a, b)
    require(all(in_span(a, b, c) for c in six), "pencil rank exceeds two")
    pivot = next((t for t in combinations(range(4), 2)
                  if a[t[0]]*b[t[1]] != a[t[1]]*b[t[0]]), None)
    i, j = pivot
    delta = a[i]*b[j]-a[j]*b[i]
    coeff = tuple((Q(c[i]*b[j]-c[j]*b[i], delta),
                   Q(a[i]*c[j]-a[j]*c[i], delta)) for c in six)
    directions = []
    for x, y in coeff:
        directions.extend(((y, -x), (-y, x)))
    directions.sort(key=cmp_to_key(angle_cmp))
    require(all(directions[k][0]*directions[(k+1)%12][1]
                - directions[k][1]*directions[(k+1)%12][0] > 0
                for k in range(12)), "pencil rays not distinct")
    rays = tuple(tuple(sign(x*u+y*v) for x, y in coeff) for u, v in directions)
    chambers = tuple(tuple(sign(x*(directions[k-1][0]+directions[k][0]) +
                                y*(directions[k-1][1]+directions[k][1]))
                           for x, y in coeff) for k in range(12))
    require(len(set(chambers)) == 12 and all(all(s for s in c) for c in chambers),
            "pencil chamber signs")
    require(all(r.count(0) == 1 for r in rays), "pencil ray signs")
    finite_checks(chambers, rays)

    # Solve the three equations on a nonsingular coordinate minor. The omitted
    # coordinate is zero. Exact witnesses, not a coefficient bound, prove fit.
    cols = next((t for t in combinations(range(4), 3)
                 if det3([a[k] for k in t], [b[k] for k in t],
                         [chart[k] for k in t])), None)
    require(cols is not None, "chart contains pencil span")
    matrix = [[Q(row[k]) for k in cols] for row in (a, b, chart)]
    determinant = det3(*matrix)

    def solve(rhs):
        out = [Q(0)]*4
        for n, col in enumerate(cols):
            m = [row[:] for row in matrix]
            for row in range(3):
                m[row][n] = rhs[row]
            out[col] = det3(*m)/determinant
        return out

    axis = solve((0, 0, chart[3]))
    require(dot(chart, axis) == chart[3] and
            all(abs(x) < radius for x in axis[:3]), "pencil axis outside cube")
    margin = min(radius-abs(x) for x in axis[:3])
    for k, expected in enumerate(chambers):
        u = directions[k-1][0]+directions[k][0]
        v = directions[k-1][1]+directions[k][1]
        direction = solve((u, v, 0))
        scale = margin/(2*(1+max(map(abs, direction[:3]))))
        witness = [p+scale*d for p, d in zip(axis, direction)]
        require(dot(chart, witness) == chart[3] and
                all(abs(x) < radius for x in witness[:3]) and
                tuple(sign(dot(c, witness)) for c in six) == expected,
                "pencil chamber witness")
    return span


def verify(data, requests, chart, radius):
    """Verify the certificate and raise ValueError on any failed condition.

    The caller must independently check any additional local apex pencils.
    Repeated pencil spans are allowed because the seed counts multiplicity.
    """
    chart = tuple(Q(x) for x in chart)
    radius = Q(radius)
    require(len(chart) == 4 and all(chart) and radius > 0, "invalid chart or radius")
    forms = [vector(v) for v in data["forms"]]
    require(forms == sorted(set(forms)), "forms must be sorted and distinct")
    form_set = set(forms)
    pencils = [[vector(v) for v in six] for six in data["pencils"]]
    spans = {}
    for six in pencils:
        require(set(six) <= form_set, "pencil form is missing")
        span = check_pencil(six, chart, radius)
        spans.setdefault(span, []).append(frozenset(six))

    e = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    s = (1, 1, 1, 1)
    pairs = {(i, j): tuple(e[i][k]+e[j][k] for k in range(4))
             for i, j in combinations(range(4), 2)}
    fixed = set(e+[s]+list(pairs.values()))
    require(fixed <= form_set, "frame form is missing")
    triples = [(e[i], e[j], p) for (i, j), p in pairs.items()]
    for j in (1, 2, 3):
        k, l = (i for i in (1, 2, 3) if i != j)
        triples.append((pairs[(0, j)], pairs[tuple(sorted((k, l)))], s))
    for raw in data["meets"]:
        require(len(raw) == 5, "bad meet")
        p, a, b, c, d = (vector(v) for v in raw)
        require({a, b, c, d} <= fixed and p not in fixed and p in form_set,
                "meet ordering or target")
        require(len({a, b, p}) == 3 and len({c, d, p}) == 3,
                "meet target coincides with a parent")
        ab, cd = wedge(a, b), wedge(c, d)
        require(ab != cd and in_span(a, b, p) and in_span(c, d, p),
                "meet is not the intersection of distinct lines")
        triples.extend(((a, b, p), (c, d, p)))
        fixed.add(p)
    for a, b, c in triples:
        require(len({a, b, c}) == 3 and in_span(a, b, c), "invalid frame triple")
        require(any({a, b, c} <= pencil for pencil in spans.get(wedge(a, b), ())),
                "missing pencil for required incidence")
    for v in requests:
        v = request_vector(v)
        require(any(same_point(v, p) for p in fixed), "request is not fixed")

    # One strict point in each feasible basis orthant. A chart with nonzero
    # coefficients misses exactly the orthant opposing every chart term.
    count = 0
    for signs in product((-1, 1), repeat=4):
        good = [k for k in range(4) if signs[k]*sign(chart[k]) == sign(chart[3])]
        if not good:
            continue
        p = [Q(signs[k])*abs(chart[3])/(8*abs(chart[k])) for k in range(4)]
        k = good[0]
        p[k] += (chart[3]-dot(chart, p))/chart[k]
        require(dot(chart, p) == chart[3] and
                all(sign(p[k]) == signs[k] for k in range(4)) and
                all(abs(x) < radius for x in p[:3]), "basis orthant witness")
        count += 1
    require(count == 15, "basis orthant count")
    return {"forms": len(forms), "pencils": len(pencils),
            "distinct_pencil_spans": len(spans), "meets": len(data["meets"]),
            "pencil_chamber_witnesses": 12*len(pencils), "basis_orthants": count}


def verify_local_pencils(data, local_pencils, chart, radius):
    """Check independently supplied local pencils and their chart witnesses.

    The caller supplies the six reconstructed local pencils. Checks inside
    local boxes and on both sides of their transverse forms are separate.
    """
    chart = tuple(Q(x) for x in chart)
    radius = Q(radius)
    require(len(chart) == 4 and all(chart) and radius > 0, "invalid chart or radius")
    forms = {vector(v) for v in data["forms"]}
    local_pencils = list(local_pencils)
    require(len(local_pencils) == 6, "expected six local pencils")
    for six in local_pencils:
        pencil = [canonical_request(v) for v in six]
        require(set(pencil) <= forms, "local pencil form is missing")
        check_pencil(pencil, chart, radius)
    return {"local_pencils": 6, "local_chart_witnesses": 72}
