"""Exact finite permutation calculations for the spectral comparison.

The algebra of the cancellation and conjugation averages applies at
small k. These checks do not test the large-k contraction estimate.
"""
from collections import defaultdict
from itertools import combinations, permutations


def parts(p):
    seen = set()
    result = []
    for i in range(len(p)):
        if i in seen:
            continue
        cycle = []
        while i not in seen:
            seen.add(i)
            cycle.append(i)
            i = p[i]
        result.append(cycle)
    return result


def compose(a, b):
    return tuple(a[i] for i in b)


def test_degree(values, m, k):
    """Sum both signed and unsigned functions on every k-pin fiber."""
    checked = 0
    for pins in combinations(range(m), k):
        counts = defaultdict(int)
        signed = defaultdict(int)
        for q, (v, sign) in values.items():
            images = tuple(q[i] for i in pins)
            counts[images] += v
            signed[images] += v * sign
        assert not any(counts.values())
        assert not any(signed.values())
        checked += len(counts)
    return checked


def test_covariance(values, gamma):
    """Conjugator average and commuting double-transposition projections."""
    m = len(gamma)
    chosen = []
    for part in parts(gamma):
        chosen.extend(part[0:len(part) // 2 * 2:2])
    assert not set(chosen).intersection(map(gamma.__getitem__, chosen))
    pairs = list(zip(chosen[::2], chosen[1::2]))
    if not pairs:
        return 0
    # Use all available disjoint pairs to exercise the exact identity.
    conjugates = []
    for mask in range(1 << len(pairs)):
        tau = list(range(m))
        nu = list(range(m))
        for bit, (i, j) in enumerate(pairs):
            if mask & (1 << bit):
                tau[i], tau[j] = j, i
                nu[i], nu[j] = j, i
                nu[gamma[i]], nu[gamma[j]] = gamma[j], gamma[i]
        conjugate = compose(tau, compose(gamma, tau))
        assert conjugate == compose(nu, gamma)
        conjugates.append(conjugate)
    cov = [sum(v * values[compose(q, g)][0]
               for q, (v, _) in values.items() if v)
           for g in conjugates]
    assert all(i == cov[0] for i in cov)
    # Iterate I+R_nu on the first factor without denominator 2.
    projected = {q: v for q, (v, _) in values.items()}
    for i, j in pairs:
        nu = list(range(m))
        nu[i], nu[j] = j, i
        nu[gamma[i]], nu[gamma[j]] = gamma[j], gamma[i]
        projected = {q: v + projected[compose(q, nu)]
                     for q, v in projected.items()}
    numerator = sum(v * values[compose(q, gamma)][0]
                    for q, v in projected.items() if v)
    assert numerator == sum(cov)
    return len(cov)


def run():
    fibers = conjugations = permutations_seen = nonzero = 0
    for m in range(4, 9):
        labels = range(m)
        types = {}
        representatives = {}
        for q in permutations(labels):
            profile = tuple(sorted(map(len, parts(q))))
            types[q] = profile
            representatives.setdefault(profile, q)
        permutations_seen += len(types)
        for k in range(0, 3):
            def good(profile):
                return profile[0] > k and len(profile) % 2 == 1
            h = sum(map(good, types.values()))
            # f multiplied by the exact cardinality of H.
            values = {
                q: (m * h * (len(pr) == 1) - len(types) * good(pr),
                    (-1) ** (m - len(pr))) for q, pr in types.items()
            }
            assert sum(v*v for v, _ in values.values()) == (
                len(types) * (m*h*h - h*len(types)))
            fibers += test_degree(values, m, k)
            if any(v for v, _ in values.values()):
                nonzero += 1
                for gamma in representatives.values():
                    conjugations += test_covariance(values, gamma)
    print(f'PASS spectral algebra m=4..8 k=0..2 permutations={permutations_seen}'
          f' nonzero_functions={nonzero} fibers={fibers}'
          f' conjugates={conjugations}')


if __name__ == '__main__':
    run()
