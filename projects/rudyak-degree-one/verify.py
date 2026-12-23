#!/usr/bin/env python3
"""Checks of the finite claims in "Degree-one maps can raise the Lusternik-Schnirelmann category".
Python standard library only. The proof in the paper is by hand; this script does not replace it.

  1. Lemma 2.3: im D and the classes u1 u2^b u3^c form a Z-basis, D = u1 + u2 + u3 (total exponent 3..13).
  2. Remark after Lemma 3.2: the shuffle product [u] * [u^2] is +- the generator.
  3. Lemma 4.2: [i2,[J,J]] = +-2 [[i2,J],J] in the graded tensor algebra.
  4. Proposition 2.4 and Remark 2.5: arithmetic in pi_18(S^8). The relations of Table 2 are inputs.
  5. Lemma 4.1 and Proposition 5.1: connectivity bounds for F_2(S^3) -> F_2(N) and F_2(Q) -> F_2(N).
  6. Section 7: homology of the unstable Lambda algebra. This tests eta_8^2 eps_10 = [i8,i8] eta_15^3
     without Table 2, but only at the level of the E_2-term.

Run: python3 verify.py      (exit code 0 = every check passed)
"""
import itertools
import sys
import time
from functools import lru_cache

sys.setrecursionlimit(100000)
START = time.time()


def check(name, ok, info=""):
    print(("ok    " if ok else "FAIL  ") + name + (f"  [{info}]" if info else ""))
    if not ok:
        sys.exit(1)


# ------------------------------------------------------------------ 1
# H_*(F_2) is spanned by u1^a u2^b u3^c with a, b, c >= 1 in degree 2(a+b+c) + 2.

def monos(total):
    return [(a, b, total - a - b) for a in range(1, total - 1) for b in range(1, total - a)]


def unimodular(rows):
    """True if the integer rows form a square matrix of determinant +-1 (fraction-free)."""
    m, n = [list(r) for r in rows], len(rows)
    if any(len(r) != n for r in m):
        return False
    prev, sign = 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if m[i][k]), None)
            if swap is None:
                return False
            m[k], m[swap], sign = m[swap], m[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return abs(m[n - 1][n - 1]) == 1


ok = True
for total in range(3, 14):
    basis = monos(total)
    index = {x: i for i, x in enumerate(basis)}
    rows = []
    for a, b, c in (monos(total - 1) if total > 3 else []):       # image of D
        row = [0] * len(basis)
        for y in ((a + 1, b, c), (a, b + 1, c), (a, b, c + 1)):
            row[index[y]] += 1
        rows.append(row)
    for x in basis:                                               # classes u1 u2^b u3^c
        if x[0] == 1:
            rows.append([int(i == index[x]) for i in range(len(basis))])
    ok = ok and unimodular(rows)
check("im D and the classes u1 u2^b u3^c form a Z-basis of H_*(F_2(S^3))", ok, "total exponent 3..13")
# The first two degrees of F_2(S^3): one 8-cell, three 10-cells.
check("H_8(F_2) = Z and H_10(F_2) = Z^3", (len(monos(3)), len(monos(4))) == (1, 3))

# ------------------------------------------------------------------ 2
# In the bar construction [a|b] has degree |a| + |b| + 2 and d[a|b] = +-[ab]; |u^k| = 2k.
# The shuffle product of [u] (degree 3) and [u^2] (degree 5) is [u|u^2] + (-1)^(3*5) [u^2|u].
shuffle = {(1, 2): 1, (2, 1): (-1) ** (3 * 5)}
d_uuu = {(2, 1): 1, (1, 2): -1}                                   # d[u|u|u], generator of H_8(P^2)
check("[u] * [u^2] = -d[u|u|u] (the identity in the sketch of Remark 3.3)", all(shuffle[k] == -d_uuu[k] for k in shuffle))

# ------------------------------------------------------------------ 3
# Samelson products: [x,y] = xy - (-1)^(|x||y|) yx with |i2| = 1 and |J| = 7.
DEG = {"x": 1, "y": 7}


def mul(p, q):
    out = {}
    for (a, s), (b, t) in itertools.product(p.items(), q.items()):
        out[a + b] = out.get(a + b, 0) + s * t
    return out


def add(p, q, k=1):
    out = dict(p)
    for a, s in q.items():
        out[a] = out.get(a, 0) + k * s
    return {a: s for a, s in out.items() if s}


def deg(p):
    return sum(DEG[c] for c in next(iter(p)))


def br(p, q):
    return add(mul(p, q), mul(q, p), -((-1) ** (deg(p) * deg(q))))


x, y = {"x": 1}, {"y": 1}
lhs, rhs = br(x, br(y, y)), br(br(x, y), y)
check("[i2,[J,J]] = +-2 [[i2,J],J], and [[i2,J],J] is not 0",
      bool(rhs) and (not add(lhs, rhs, -2) or not add(lhs, rhs, 2)))

# ------------------------------------------------------------------ 4
# pi_18(S^8; 2) = Z8{a} + Z8{b} + Z2{c}, a = sigma_8 nu_15, b = nu_8 sigma_11, c = eta_8 mu_9.
# [i8,i8] nu_15 = +-(2a - x b) with x odd; eta_15^3 = 4 nu_15 (2-primary); eta_8^2 eps_10 = 4b.
ok = True
for sgn, odd_x in itertools.product((1, -1), (1, 3, 5, 7)):
    w = (2 * sgn % 8, -sgn * odd_x % 8)
    ok = ok and tuple(4 * v % 8 for v in w) == (0, 4)
check("[i8,i8] eta_15^3 = 4 nu_8 sigma_11, not 0, for both signs and every odd x", ok)
# Second route: orders 128 and 16 force ker(E) to have order >= 8; it is a quotient of Z8.
check("|pi_18(S^8;2)| / |pi_19(S^9;2)| = 8 = |pi_18(S^15;2)|", (8 * 8 * 2) // (8 * 2) == 8)

# ------------------------------------------------------------------ 5
# If B is A with cells of dimension >= c attached, Loop(A) -> Loop(B) has relative cells of
# dimension >= c - 1. A join with a complex whose bottom cell is e^m adds m + 1.
def f2_relative(first_cell, bottom_cell_of_loops):
    return first_cell - 1 + 2 * (bottom_cell_of_loops + 1)


check("F_2(S^3) -> F_2(N): iso on pi_i for i <= 19", f2_relative(16, 2) - 2 >= 19, f"relative cells from {f2_relative(16, 2)}")
check("F_2(Q) -> F_2(N): iso on pi_18", f2_relative(19, 2) - 2 >= 18, f"relative cells from {f2_relative(19, 2)}")
check("dimensions: dim N = 3 + 16 = 19 = 2 + 17 = dim X; o in pi_18(S^8), kappa in pi_17(S^8)", 3 + 16 == 19 == 2 + 17)


# ------------------------------------------------------------------ 6
# H(Lambda(n)) is the E_2 term of the unstable Adams spectral sequence of S^n.
# Relations: L_i L_(2i+1+n) = sum_j C(n-j-1, j) L_(i+n-j) L_(2i+1+j).
# Differential: d L_n = sum_(j>=1) C(n-j, j) L_(n-j) L_(j-1).
def odd(n, k):
    return 0 <= k <= n and (k & (n - k)) == 0


@lru_cache(maxsize=None)
def reduce_word(w):
    for k in range(len(w) - 1):
        i, m = w[k], w[k + 1]
        if m > 2 * i:
            n, out = m - 2 * i - 1, set()
            for j in range(n + 1):
                if odd(n - j - 1, j):
                    out ^= reduce_word(w[:k] + (i + n - j, 2 * i + 1 + j) + w[k + 2:])
            return frozenset(out)
    return frozenset([w])


@lru_cache(maxsize=None)
def d_word(w):
    out = set()
    for k, n in enumerate(w):
        for j in range(1, n + 1):
            if odd(n - j, j):
                out ^= reduce_word(w[:k] + (n - j, j - 1) + w[k + 1:])
    return frozenset(out)


def diff(v):
    out = set()
    for w in v:
        out ^= d_word(w)
    return frozenset(out)


@lru_cache(maxsize=None)
def admissible(n, s, t):
    def go(s, t, top):
        if s == 0:
            return [()] if t == 0 else []
        return [(i,) + r for i in range(min(top, t) + 1) for r in go(s - 1, t - i, 2 * i)]
    return go(s, t, n - 1)


def remainder(v, ech):
    v, done = set(v), set()
    while v:
        p = max(v)
        if p in ech:
            v ^= ech[p]
        else:
            done.add(p)
            v.discard(p)
    return frozenset(done)


@lru_cache(maxsize=None)
def boundaries(n, s, t):
    ech = {}
    for w in (admissible(n, s - 1, t + 1) if s > 0 else []):
        v = remainder(d_word(w), ech)
        if v:
            ech[max(v)] = v
    return ech


def is_zero(n, s, t, v):
    return not remainder(v, boundaries(n, s, t))


@lru_cache(maxsize=None)
def homology(n, s, t):
    ech, cycles = {}, []
    for w in admissible(n, s, t):
        img, src = set(d_word(w)), {w}
        while img and max(img) in ech:
            e_img, e_src = ech[max(img)]
            img ^= e_img
            src ^= e_src
        if img:
            ech[max(img)] = (frozenset(img), frozenset(src))
        else:
            cycles.append(frozenset(src))
    found, reps = dict(boundaries(n, s, t)), []
    for c in cycles:
        r = remainder(c, found)
        if r:
            found[max(r)] = r
            reps.append(c)
    return reps


ok = all(not diff(d_word(w)) and all(v[0] < n for v in d_word(w))
         for n, s, t in itertools.product((3, 5, 8, 9), range(1, 9), range(0, 13)) for w in admissible(n, s, t))
check("Lambda algebra: d d = 0 and d preserves Lambda(n)", ok)
stable = [sum(len(homology(20, s, t)) for s in range(1, 9)) for t in range(1, 10)]
check("Lambda algebra: stable E_2 ranks in stems 1-9", stable == [1, 1, 3, 0, 0, 1, 4, 2, 3], str(stable))
rank = {n: sum(len(homology(n, s, 10)) for s in range(1, 12)) for n in (5, 8, 9)}
check("Lambda algebra: stem 10 ranks 4, 7, 4 on S^5, S^8, S^9 = log2 of Toda's orders 16, 128, 16",
      rank == {5: 4, 8: 7, 9: 4}, str(rank))
wh = diff(frozenset([(8, 1, 1, 1)]))                              # [i8,i8] eta_15^3
s = len(next(iter(wh)))
check("Lambda algebra: [i8,i8] eta^3 is not 0 on S^8 and 0 on S^9", not is_zero(8, s, 10, wh) and is_zero(9, s, 10, wh),
      f"filtration {s}")
# Unstable composition product eta_8 eta_9 eps_10 on S^8, with eps the one class of S^3 in stem 8, filtration 3.
eps_classes = homology(3, 3, 8)
o = frozenset()
for w in (eps_classes[0] if len(eps_classes) == 1 else ()):
    o ^= reduce_word((1, 1) + w)
check("Lambda algebra: eps is the only class of S^3 in stem 8, filtration 3", len(eps_classes) == 1)
check("Lambda algebra: stem 10, filtration 5 has rank 1 on S^8 and 0 on S^9",
      (len(homology(8, 5, 10)), len(homology(9, 5, 10))) == (1, 0))
check("Lambda algebra: eta^2 eps is not 0 on S^8, equals [i8,i8] eta^3 there, and is 0 on S^9",
      not is_zero(8, s, 10, o) and is_zero(8, s, 10, o ^ wh) and is_zero(9, s, 10, o))
nu_sigma_4 = reduce_word((3, 7, 0, 0))
check("Lambda algebra (a limit of this test): the product cycle for 4 nu_8 sigma_11 is 0, so that relation is not seen",
      not nu_sigma_4)
hits = []
for r in range(1, 4):
    for combo in itertools.combinations(homology(3, s + 1, 12), r):
        v = set()
        for c in combo:
            v ^= c
        hopf = frozenset(w[1:] for w in v if w[0] == 2)           # Hopf invariant, on S^5
        if hopf and not is_zero(5, s, 10, hopf):
            hits.append(all(not is_zero(n, s, 10, hopf) for n in (5, 6, 7, 8)) and is_zero(9, s, 10, hopf)
                        and is_zero(8, s, 10, hopf ^ wh))
check("Lambda algebra: a class of S^3 in stem 12 has Hopf invariant = [i8,i8] eta^3 on S^8", bool(hits) and all(hits),
      f"{len(hits)} class(es)")

print(f"all checks passed in {time.time() - START:.1f} s")
