"""Independent brute checks for the reference solver. Run python3 -B check_solver.py."""
from itertools import permutations, product
from random import Random

from atsp import exact_atsp, parameters, prepare

SEED = 20261218


def verify_cutoffs():
    samples = list(range(2, 100)) + [2**a + b for a in (32, 128, 512)
                                              for b in (-1, 0, 1)]
    for n in samples:
        L, ell, s0, s1 = parameters(n)
        if not 2**(L - 1) < n <= 2**L or not (ell >= 1 and 2**ell >= L):
            raise AssertionError(('logarithm', n))
        if ell > 1 and 2**(ell - 1) >= L:
            raise AssertionError(('ell', n))
        if not 2 <= s0 <= s1 <= n:
            raise AssertionError(('order', n))
        for s, power, lpower in [(s0, 2, 24), (s1, 100, 123)]:
            limit = n**(power // 2)
            if ((s > 2 and s**power * L**lpower > limit)
                    or (s+1)**power * L**lpower <= limit):
                raise AssertionError(('cutoff', n, s))
    print('PASS exact cutoffs, %d values of n' % len(samples))


def brute_tour(c):
    n = len(c)
    return min(sum(c[i][j] for i, j in zip((0,)+p, p+(0,)))
               for p in permutations(range(1, n)))


def validate_tour(c, target, actual, cutoffs):
    n = len(c)
    value, p = actual
    i = 0
    visited = set()
    for _ in range(n):
        if i in visited or i < 0 or i >= n:
            raise AssertionError(('invalid tour', c, p, cutoffs))
        visited.add(i)
        i = p[i]
    if i != 0 or value != target or sum(c[i][p[i]] for i in visited) != target:
        raise AssertionError(('wrong optimum', c, p, target, value, cutoffs))


def verify_phase_one(c, base, cutoffs):
    cost, first, (value, p), second = prepare(c, base, test_cutoffs=cutoffs)
    n = len(c)

    def feasible(q):
        return all(any(q[i] != j for i, j in clause) for clause in first)

    best = min(sum(cost[i][j] for i, j in enumerate(q))
               for q in permutations(range(n)) if feasible(q))
    if not feasible(p) or value != best or sum(cost[i][p[i]] for i in range(n)) != best:
        raise AssertionError(('phase one', c, base, cutoffs, best, value))
    U = {i for group in first for i, _ in group}
    s0, s1 = cutoffs
    expected = []
    for start in range(n):
        i, z = start, []
        while not z or i != start:
            z.append(i)
            i = p[i]
        if start == min(z) and s0 <= len(z) < s1 and not U.intersection(z):
            expected.append(tuple((j, p[j]) for j in z))
    expected.sort(key=lambda clause: (len(clause), clause[0][0]))
    if tuple(expected) != second:
        raise AssertionError(('phase two clauses', c, base, cutoffs))
    return int(bool(second)), int(bool(first and second))


def check(c, base, verify):
    target = brute_tour(c)
    n = len(c)
    overrides = [None, (2, n), (max(2, n // 2), n), (n, n)]
    for cutoffs in overrides:
        validate_tour(c, target, exact_atsp(c, base, test_cutoffs=cutoffs), cutoffs)
    if verify:
        return verify_phase_one(c, base, (2, n))
    return 0, 0


def main():
    verify_cutoffs()
    rng = Random(SEED)
    matrices = phase_checks = appended = both = 0
    for n in range(2, 5):
        for bits in product((0, 1), repeat=n * (n-1)):
            it = iter(bits)
            c = [[next(it) if i != j else None for j in range(n)] for i in range(n)]
            a, b = check(c, 1, True)
            matrices += 1
            phase_checks += 1
            appended += a
            both += b
    print('PASS exhaustive binary off-diagonal matrices n=2..4 count=%d' % matrices)
    for n in range(5, 10):
        for base in [7, 2**40]:
            for trial in range(12):
                c = [[rng.randrange(base+1) if i != j else None for j in range(n)]
                     for i in range(n)]
                verify = trial == 0
                a, b = check(c, base, verify)
                matrices += 1
                phase_checks += int(verify)
                appended += a
                both += b
    print('PASS seeded n=5..9 seed=%d bases=7,2**40 trials=12 per pair' % SEED)
    print('PASS phase-one optimum and phase-two additions checked on %d matrices'
          % phase_checks)
    print('PASS nonempty additions on %d checks, both phases nonempty on %d'
          % (appended, both))
    if not both:
        raise AssertionError('missing two-phase coverage')
    print('PASS optimal tours on %d matrices, %d solver calls' % (matrices, 4*matrices))


if __name__ == '__main__':
    main()
