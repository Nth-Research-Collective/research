"""Generate the exact semialgebraic code and its incidence certificate."""

import argparse
from fractions import Fraction as Q
import json

from incidence import build


E = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
H = ((0, 0, 1, 0), (64, 1, 1, -1), (1, 0, 0, -1),
     (0, 0, 1, 0), (-32, 64, 1, -1), (0, 1, 0, -1))
A = ((0, 0, 2, 1), (2, 0, 1, 1), (-1, 0, -1, 1),
     (0, 0, 2, 1), (0, 2, 1, 1), (0, -1, -1, 1))
B = ((0, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1),
     (0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1))
DELTA = Q(1, 1024)
R = Q(1, 2**24)
ELL = (Q(1287, 4), Q(479, 128))
G = ((64, Q(1, 2)), (Q(1, 2), Q(1, 32)))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def combine(a, b, u=1, v=1):
    return tuple(u * x + v * y for x, y in zip(a, b, strict=True))


def product(a, b):
    return tuple(tuple(dot(r, c) for c in zip(*b)) for r in a)


def inverse(columns):
    rows = [list(map(Q, r + e)) for r, e in zip(zip(*columns), E)]
    for i in range(4):
        j = next(j for j in range(i, 4) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(4):
            if i != j:
                rows[j] = combine(rows[j], rows[i], 1, -rows[j][i])
    return tuple(tuple(r[4:]) for r in rows)


def project(p, a, h):
    return combine(p, a, Q(1, 2), -Q(dot(h, p), 2 * dot(h, a)))


def linear(row):
    return {"lin": [str(x) for x in row]}


def region(tests, coords=None):
    out = [linear(r) for r in tests]
    if coords is not None:
        disk = ((R**2, 0, 0, 0), (0, -G[0][0], -G[0][1], 0),
                (0, -G[1][0], -G[1][1], 0), (0, 0, 0, 0))
        m = product(tuple(zip(*coords)), product(disk, coords))
        out.append({"quad": [[str(x) for x in row] for row in m]})
    return out


def generate():
    """Build a chart, an ordered sign family, and 18 auxiliary predicates."""
    requests = list(E + H)
    regions = {}
    w = E[3]
    j1, j2 = ((1, 0, 0, -ELL[0]), (0, 1, 0, -ELL[1]))
    for i, (a, b, h) in enumerate(zip(A, B, H)):
        target = H[(i + 1) % 6]
        for j in range(3):
            requests.extend(combine(w, E[j], DELTA - s * b[j], s) for s in (-1, 1))
        offset = combine(b, a, 1, -1)
        k = next(j for j in range(3) if offset[j])
        local = [combine(E[j], w, 1, -a[j]) for j in range(3)]
        s = tuple(Q(x, offset[k]) for x in local[k])
        r, q = (combine(local[j], s, 1, -offset[j]) for j in range(3) if j != k)
        requests.extend((q, r, *(combine(s, r, 1, -j) for j in range(5))))
        regions[f"W{i}"] = region([w] + [combine(w, v, Q(1, 4), sign)
                                        for v in (s, r, q) for sign in (-1, 1)])
        d = next(E[j] for j in range(3) if h[j])
        cu = inverse((b, j1, j2, d))
        cv = inverse((b, j1, j2, a))
        regions[f"U{i}"] = region([cu[0], combine(w, cu[3], DELTA/4, -1),
                                    combine(w, cu[3], DELTA/4, 1)], cu)
        kw = combine(w, cv[3], 1, -1)
        regions[f"V{i}"] = region([cv[0], kw, combine(w, kw, 2, -1)], cv)
        j1, j2 = project(j1, a, target), project(j2, a, target)
    incidence = build(requests)
    bound = max(abs(c) for v in incidence["forms"] for c in v)
    n = 100 + 6 * bound**3
    return {"format": "klr-code/v1", "chart": [str(Q(1, n**i)) for i in (1, 2, 3, 0)],
            "radius": 10 * (bound + 1)**2 * n**3,
            "incidence": incidence, "regions": regions}


def word_at(data, xyz):
    """Evaluate the generated predicates at a rational point in the g-chart."""
    x, y, z = map(Q, xyz)
    if max(abs(x), abs(y), abs(z)) >= data["radius"]:
        return []
    g = list(map(Q, data["chart"]))
    p = (x, y, z, 1 - dot(g[:3], (x, y, z)))
    word = ["D"]
    for i, h in enumerate(data["incidence"]["forms"], 1):
        value = dot(h, p)
        if value:
            word.append(f"{i}{'+' if value > 0 else '-'}")
    for name, tests in sorted(data["regions"].items()):
        for test in tests:
            if "lin" in test:
                value = dot(list(map(Q, test["lin"])), p)
            else:
                value = dot(p, [dot(list(map(Q, row)), p) for row in test["quad"]])
            if value <= 0:
                break
        else:
            word.append(name)
    return word


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", metavar=("X", "Y", "Z"), nargs=3)
    args = parser.parse_args()
    data = generate()
    print(json.dumps(data if args.word is None else word_at(data, args.word),
                     separators=(",", ":"), sort_keys=True))
