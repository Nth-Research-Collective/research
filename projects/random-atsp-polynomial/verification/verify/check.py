"""Exhaustive finite checks of two permutation identities."""
from fractions import Fraction
from itertools import permutations
from math import comb


def cycles(p):
    seen = set()
    for start in range(len(p)):
        if start not in seen:
            cycle, i = [], start
            while i not in seen:
                seen.add(i)
                cycle.append(i)
                i = p[i]
            yield cycle


def one_cycle(p):
    i = 0
    for step in range(1, len(p) + 1):
        i = p[i]
        if i == 0:
            return step == len(p)
    raise ValueError("invalid permutation")


def product(p, q):
    return tuple(p[i] for i in q)


def hooks(profile):
    # Coefficients of product_a (1 - (-z)^a), then divide by 1 + z.
    c = [1]
    for a in profile:
        c.extend([0] * a)
        for j in range(len(c) - 1, a - 1, -1):
            c[j] -= (-1) ** a * c[j - a]
    for j in range(1, len(c)):
        c[j] -= c[j - 1]
    if c.pop() != 0:
        raise ArithmeticError("nonzero remainder")
    return c


def check_hooks(n):
    classes = {}
    for p in permutations(range(n)):
        a = tuple(sorted(map(len, cycles(p))))
        classes.setdefault(a, []).append(p)
    for a, group in classes.items():
        for b, representatives in classes.items():
            q = representatives[0]
            hits = sum(one_cycle(product(p, q)) for p in group)
            actual = Fraction(hits, len(group))
            formula = sum(Fraction((-1) ** k * u * v, n * comb(n - 1, k))
                          for k, (u, v) in enumerate(zip(hooks(a), hooks(b))))
            if actual != formula:
                raise AssertionError((n, a, b, actual, formula))
    return len(classes) ** 2


def check_compression(n):
    count = 0
    for p in permutations(range(n)):
        parts = list(cycles(p))
        for h in range(1, n + 1):
            # Marked set H = {0,...,h-1}. The first return is defined on H.
            hit_all = all(min(c) < h for c in parts)
            first = []
            for i in range(h):
                j = p[i]
                while j >= h:
                    j = p[j]
                first.append(j)
            for q in permutations(range(h)):
                extended = q + tuple(range(h, n))
                direct = one_cycle(product(p, extended))
                reduced = hit_all and one_cycle(product(first, q))
                if direct != reduced:
                    raise AssertionError((n, p, h, q, direct, reduced))
                count += 1
    return count


if __name__ == "__main__":
    pairs = sum(check_hooks(n) for n in range(1, 8))
    cases = sum(check_compression(n) for n in range(1, 7))
    print(f"PASS hook formula, {pairs} ordered profile pairs through n=7")
    print(f"PASS compression, {cases} triples through n=6")
