"""Remark 4.3: n_s >= m^4 / G(e_1) with a source -h sum (b + b^*).  Standard library only.

Hard-core bosons on rings of 3 to 6 sites, grand canonical, positive temperature.
The stiffness is the exact second derivative of the free energy in the uniform twist.
"""
import math
from itertools import product

from ed import dot, eigh


def check(v, t, mu, beta, h):
    dim = 2 ** v
    ham = [[0.0] * dim for _ in range(dim)]
    cur = [[0.0] * dim for _ in range(dim)]  # current = i * cur, cur real antisymmetric
    dia = [[0.0] * dim for _ in range(dim)]
    for s in range(dim):
        ham[s][s] = -mu * bin(s).count("1")
        for x in range(v):
            ham[s ^ (1 << x)][s] -= h
            y = (x + 1) % v
            if s >> x & 1 and not s >> y & 1:  # hop x -> y is b_y^* b_x
                r = s ^ (1 << x) ^ (1 << y)
                for a, b, sign in ((r, s, 1.0), (s, r, -1.0)):
                    ham[a][b] -= t
                    dia[a][b] += t
                    cur[a][b] -= sign * t
    e, u = eigh(ham)
    w = [math.exp(-beta * (ei - min(e))) for ei in e]
    p = [wi / sum(w) for wi in w]
    apply = lambda op, vec: [dot(row, vec) for row in op]
    mean = lambda op: sum(p[k] * dot(u[k], apply(op, u[k])) for k in range(dim))
    curvature = mean(dia)
    for n in range(dim):
        cv = apply(cur, u[n])
        for k in range(dim):
            diff = e[n] - e[k]
            kernel = beta * p[k] if abs(diff) < 1e-9 else (p[k] - p[n]) / diff
            curvature -= kernel * dot(u[k], cv) ** 2
    stiffness = curvature / (2 * t * v)
    m = sum(p[k] * sum(u[k][s ^ 1] * u[k][s] for s in range(dim) if s & 1) for k in range(dim))
    g1 = sum(p[k] * sum(u[k][s ^ 1 ^ 2] * u[k][s] for s in range(dim) if s >> 1 & 1 and not s & 1)
             for k in range(dim))
    return stiffness / (m ** 4 / g1)


def main():
    ratios = [check(v, 1.0, mu, beta, h) for v, mu, beta, h in
              product((3, 4, 5, 6), (0.0, 0.7), (0.5, 2.0, 8.0), (0.1, 1.0))]
    print(f"cases: {len(ratios)}  smallest n_s / (m^4/G1): {min(ratios):.4f}")
    assert min(ratios) >= 1.0
    print("PASS")


if __name__ == "__main__":
    main()
