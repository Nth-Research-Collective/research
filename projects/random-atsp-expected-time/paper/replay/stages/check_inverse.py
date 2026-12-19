"""Finite checks of the marked-row witnesses and exponent inequalities.

All single switches of a given length are conjugate, so the first
test fixes the switch and ranges over every underlying permutation.
The second checks first-return exposures with arbitrary collisions
and across multiple supports.  Neither test checks a limiting law.
"""
from itertools import permutations


def cycles(p):
    seen = set()
    for x in range(len(p)):
        if x in seen:
            continue
        part = set()
        while x not in seen:
            part.add(x)
            seen.add(x)
            x = p[x]
        assert x in part
        yield part


def test_witness():
    cases = 0
    for n in range(2, 8):
        for length in range(2, n + 1):
            support = set(range(length))
            for p in permutations(range(n)):
                after = p[1:length] + p[:1] + p[length:]
                old, new = list(cycles(p)), list(cycles(after))
                affected = set().union(*(s for s in old if s & support))
                for s in old:
                    if len(s & support) != 1:
                        continue
                    marks = support - s
                    for c in new:
                        if c & affected:
                            assert c & marks
                    # Equivalently, the absence of marked short cycles
                    # allows this test to pass at every applicable cutoff.
                    for h in range(len(s), n+1):
                        if any(c & marks and len(c) <= h for c in old+new):
                            continue
                        assert all(not (c & support) or len(c) > h
                                   for c in old if c != s)
                        assert all(not (c & affected) or len(c) > h
                                   for c in new)
                    cases += 1
    return cases


def test_returns():
    # Marks within each support start unexposed.  Arbitrary exposed
    # targets outside them, including the support's sole hit, are
    # allowed. A short return in either of the two maps suffices.
    n = 8
    supports = [(0, 1, 2), (3, 4), (5, 6, 7)]
    counts = [0, 0, 0]
    for q in permutations(range(n)):
        for h in (1, 3, 5):
            table = {j: x for j, x in enumerate(q) if x in {0, 3, 5}}
            for support in supports:
                marks = support[1:]
                if set(table.values()).intersection(marks):
                    counts[2] += 1
                    continue
                sigma = dict(zip(support, support[1:] + support[:1]))
                paths = []
                for shift in ({}, sigma):
                    for v in marks:
                        x, path = v, []
                        for _ in range(h):
                            col = shift.get(x, x)
                            x = q[col]
                            path.append(col)
                            if x == v:
                                assert col not in table
                                assert col not in path[:-1]
                                paths.append(path)
                                break
                if not paths:
                    continue
                for col in paths[0][:-1]:
                    counts[int(col in table)] += 1
                    table[col] = q[col]
                col = paths[0][-1]
                assert col not in table and q[col] in marks
                table[col] = q[col]
    assert min(counts) > 0
    return counts


def test_powers():
    # Exponents of r, measured in units of 1e-5.  Path lengths are
    # divided by H and the exposure budget by sqrt(nr).
    K, J, M, N = 800, 900, 1100, 110000
    b, short, p, total = -4500, 1, -3000, 1200
    assert M + short < total
    assert total + p < -1200
    assert N - 5100 + p - 100000 > 1800
    assert K < J < 1000 < M
    assert 2*M + b + short < 0
    assert total + b < 0
    assert 100000 + max(J, M) < N
    assert K + 5000 < 6000


if __name__ == "__main__":
    print("Checked single-hit switches", test_witness())
    print("Fresh, repeated, and collateral visits", test_returns())
    test_powers()
    print("Exponent checks passed")
