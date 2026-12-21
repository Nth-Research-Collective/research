"""Check an exported KLR code without importing its generator."""

from copy import deepcopy
from fractions import Fraction as Q
import json
import sys

from verify_incidence import require, verify as verify_frame, verify_local_pencils


UNITS = tuple(tuple(int(j == i) for j in range(4)) for i in range(4))
W = UNITS[3]
PLANES = ((0, 0, 1, 0), (64, 1, 1, -1), (1, 0, 0, -1), (0, 0, 1, 0),
          (-32, 64, 1, -1), (0, 1, 0, -1))
CENTERS = ((0, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 0, 0, 1),
           (0, 0, 1, 1), (0, 1, 1, 1))
DELTA = Q(1, 2**10)
R = Q(1, 2**24)
ELL = (Q(1287, 4), Q(479, 128))
GRAM = ((64, Q(1, 2)), (Q(1, 2), Q(1, 32)))
ROT = ((1, Q(1, 64)), (-32, Q(1, 2)))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def at(m, a, b):
    return sum(a[i] * m[i][j] * b[j] for i in range(len(a)) for j in range(len(b)))


def tests_at(tests, p):
    return all(dot(row, p) > 0 for row in tests[0]) and all(at(m, p, p) > 0 for m in tests[1])


def check_region(tests, columns, expected_lin, disk):
    """Pull exported tests back to independent parameter coordinates."""
    linear, quadratic = tests
    require(tuple(tuple(dot(r, c) for c in columns) for r in linear) == tuple(expected_lin),
            "linear predicate pullback mismatch")
    expected_quad = ((R**2, 0, 0, 0), (0, -GRAM[0][0], -GRAM[0][1], 0),
                     (0, -GRAM[1][0], -GRAM[1][1], 0), (0, 0, 0, 0))
    require(len(quadratic) == int(disk), "wrong number of quadratic tests")
    if disk:
        require(tuple(tuple(at(quadratic[0], a, b) for b in columns) for a in columns)
                == expected_quad, "disk predicate pullback mismatch")


def decode_regions(regions):
    out = {}
    for name, tests in regions.items():
        linear, quadratic = [], []
        for test in tests:
            if set(test) == {"lin"}:
                row = tuple(map(Q, test["lin"]))
                require(len(row) == 4, "linear predicate dimension")
                linear.append(row)
            else:
                require(set(test) == {"quad"}, "unknown predicate")
                matrix = tuple(tuple(map(Q, row)) for row in test["quad"])
                require(len(matrix) == 4 and all(len(row) == 4 for row in matrix),
                        "quadratic predicate dimension")
                quadratic.append(matrix)
        out[name] = (linear, quadratic)
    require(set(out) == {f"{name}{i}" for name in "UVW" for i in range(6)}, "region labels")
    return out


def verify(data):
    require(set(data) == {"format", "chart", "radius", "incidence", "regions"}
            and data["format"] == "klr-code/v1", "manifest format")
    certificate = data["incidence"]
    l = max(abs(x) for v in certificate["forms"] for x in v)
    n = 100 + 6 * l**3
    g = tuple(map(Q, data["chart"]))
    radius = data["radius"]
    require(g == (Q(1, n), Q(1, n*n), Q(1, n**3), 1)
            and radius == 10 * (l+1)**2 * n**3, "wrong chart or cube")
    require(20 * sum(g[:3]) < 1 and radius > 20, "compact sets do not fit in chart")

    def in_chart_cube(p):
        gp = dot(g, p)
        return gp > 0 and max(abs(v/gp) for v in p[:3]) < radius

    q11, q12, q22 = GRAM[0][0]-Q(1, 64), GRAM[0][1], GRAM[1][1]-Q(1, 64)
    require(q11 > 0 and q11*q22 > q12*q12, "disk norm bound")
    m1, m2 = tuple(zip(*ROT))
    require(tuple(tuple(at(GRAM, a, b) for b in (m1, m2)) for a in (m1, m2)) == GRAM,
            "rotation does not preserve the disk")
    require(m1[0]*m2[1] - m1[1]*m2[0] == 1 and m1[0]+m2[1] == Q(3, 2), "rotation trace or determinant")
    require(DELTA * sum(map(abs, ELL)) < 1, "t chart does not bound section")

    regions = decode_regions(data["regions"])
    requests = list(UNITS + PLANES)
    local_pencils = []
    j_start = ((1, 0, 0, -ELL[0]), (0, 1, 0, -ELL[1]))
    js = j_start
    smallness_bounds = [Q(0), Q(0)]
    for i, (h, b) in enumerate(zip(PLANES, CENTERS, strict=True)):
        nxt = (i + 1) % 6
        h_next, bn = PLANES[nxt], CENTERS[nxt]
        a = tuple(2 * y - x for x, y in zip(b, bn, strict=True))
        diff = tuple(x - y for x, y in zip(b, a, strict=True))
        require(dot(h, b) == 0 and all(dot(h, v) == 0 for v in js), "source kernel")
        ha = dot(h_next, a)
        require(dot(h, a) != 0 and ha == -dot(h_next, b) != 0 and a[3] == b[3] == 1,
                "apex, center or target incidence")
        # Strict affine bounds on B_i certify the crossing for every source point.
        require(DELTA * sum(map(abs, h_next[:3])) < abs(ha), "box straddles target plane")
        margins = (8*R*sum(abs(v[3]) for v in js),
                   max(8*R*sum(abs(v[k]-b[k]*v[3]) for v in js) for k in range(3)))
        require(margins[0] < Q(1, 2) and margins[1] < DELTA/4, "disk leaves half-size box")
        smallness_bounds = [max(a, b) for a, b in zip(smallness_bounds, margins)]
        require(max(map(abs, a[:3])) <= 2 and max(map(abs, b[:3])) <= 1,
                "source coordinate bound needed for compact support")
        d = next(UNITS[k] for k in range(3) if h[k])
        for k in range(3):
            for sign in (-1, 1):
                requests.append(tuple(sign*UNITS[k][j] + (DELTA-sign*b[k])*W[j] for j in range(4)))

        # t,u_1,u_2,tau parameterizations. The rank check is inductive:
        # T_i is an isomorphism on the source kernel since h(a) != 0.
        kcols = (b, *js)
        kw = tuple(v[3] for v in kcols)
        check_region(regions[f"U{i}"], (*kcols, d), [UNITS[0],
                     tuple(v*DELTA/4 for v in kw) + (-1,),
                     tuple(v*DELTA/4 for v in kw) + (1,)], True)
        check_region(regions[f"V{i}"], (*kcols, a), [UNITS[0], kw + (0,), kw + (2,)], True)
        # U on h=0 has tau=0 and is in V since kw>t/2. V on h_next=0
        # is P=2T_i k. The box sign gives tau>0 there. The last-step disk
        # identity proves closure of the cycle, including this relay.

        omit = next(k for k in range(3) if diff[k])
        others = [k for k in range(3) if k != omit]
        local_cols = (diff, *(UNITS[k] for k in others), a)
        s = tuple(Q(UNITS[omit][j] - a[omit]*W[j], diff[omit]) for j in range(4))
        r, q = (tuple(UNITS[k][j] - a[k]*W[j] - diff[k]*s[j] for j in range(4)) for k in others)
        require(tuple(tuple(dot(f, v) for v in local_cols) for f in (s, r, q, W)) == UNITS,
                "local coordinate frame")
        pencil = (r, *(tuple(x-j*y for x, y in zip(s, r)) for j in range(5)))
        local_pencils.append(pencil)
        requests.extend((q, *pencil))
        check_region(regions[f"W{i}"], local_cols, [W] + [
            tuple(sign*UNITS[k][j] + W[j]*Q(1, 4) for j in range(4))
            for k in range(3) for sign in (-1, 1)], False)
        # Trigger: r=q=0 and s>0 in W. Then P=s*b+(w-s)*a, so
        # t=s, u=0 and 0<w(k)=s<w/4. These satisfy the V pullback.
        require(tuple(a[k]+diff[k] for k in range(4)) == b, "apex trigger direction")
        seen = set()
        for side in (-1, 1):
            for slope in (-1, Q(1, 2), Q(3, 2), Q(5, 2), Q(7, 2), 5):
                sr = Q(side, 32)
                for qside in (-1, 1):
                    p = tuple(sum(x*c[k] for x, c in zip((slope*sr, sr, Q(qside, 8), 1), local_cols))
                              for k in range(4))
                    require(in_chart_cube(p) and tests_at(regions[f"W{i}"], p),
                            "missing local box witness")
                    signs = tuple(dot(f, p) for f in pencil)
                    require(all(signs) and qside*dot(q, p) > 0, "wrong local chamber")
                    seen.add((tuple(v > 0 for v in signs), qside))
        require(len(seen) == 24, "local chambers on both sides")
        if i == 0:
            for side in (-1, 1):
                p = tuple(x + side*DELTA*y/8 for x, y in zip(b, d))
                require(in_chart_cube(p) and tests_at(regions["U0"], p) and side*dot(h, p) > 0,
                        "missing U0 cut witness")
        js = tuple(tuple(Q(x - Q(dot(h_next, v)*y, ha), 2) for x, y in zip(v, a)) for v in js)
        require(all(isinstance(x, (Q, int)) for v in js for x in v), "projection lost exactness")
    require(js == tuple(tuple(sum(j_start[k][i]*c[k] for k in range(2)) for i in range(4))
                        for c in (m1, m2)), "return map on t=1")
    counts = verify_frame(certificate, requests, g, radius)
    counts.update(verify_local_pencils(certificate, local_pencils, g, radius))
    counts.update(labels=1 + 18 + 2*counts["forms"], local_box_witnesses=144)
    return {**counts, "max_8R_row_bounds": list(map(str, smallness_bounds))}


def verify_controls(data):
    for label, mutate, expected in (
        ("relay", lambda d: d["regions"]["V0"][2]["lin"].__setitem__(3, "0"), "linear predicate"),
        ("box", lambda d: d["regions"]["W2"][1]["lin"].__setitem__(3, "0"), "linear predicate"),
        ("disk", lambda d: d["regions"]["U4"][3]["quad"][0].__setitem__(0, "1"), "disk predicate"),
        ("future parent", lambda d: d["incidence"]["meets"][0].__setitem__(1, d["incidence"]["meets"][-1][0]),
         "meet ordering"),
    ):
        bad = deepcopy(data)
        mutate(bad)
        try:
            verify(bad)
        except ValueError as exc:
            require(expected in str(exc), f"{label} rejected for the wrong reason: {exc}")
        else:
            raise ValueError(f"accepted {label} corruption")


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(json.dumps(verify(data), sort_keys=True))
    verify_controls(data)
    print("PASS: exact predicates, incidence certificate, and four corruption controls")
