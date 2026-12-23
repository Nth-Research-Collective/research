"""Replay the boundary controls in the proof audit. Uses only the stdlib."""

from fractions import Fraction
from itertools import product


def step(work, service, gap):
    """Workloads before one arrival and immediately before the next."""
    bumped = (work[0] + service, *work[1:])
    return tuple(sorted(max(value - gap, 0) for value in bumped))


def check(ok, failure):
    if not ok:
        raise AssertionError(failure)


def check_rank_and_floor():
    w = step((0, 1, 2), 3, 0)
    check(w[1] == 2 <= step((1,), 3, 0)[0], "ordinary insertion")
    check(w[1] != 1, "negative control: stale tracked rank")
    check(step(w, 10, 0)[0] == w[1], "second deletion at gap zero")

    w = (0, 2)
    check(sum(step(w, 3, 1)) - sum(w) == 3 - 2, "no floor loss")
    check(sum(step(w, 0, 1)) - sum(w) == 0 - 2 + 1, "floor loss")


def check_saturation():
    for n in (1, 2, 16, 127):
        w = (0, 2 * n)
        for _ in range(n):
            w = step(w, 2, 1)
        check(w == (n, n), "integer-scale fluid breakpoint")


def check_coupling():
    # Test two systems with initial maximum <= 4. The deterministic bound
    # has service 3 and gap 2, and it reaches (0, 1) within 7 steps.
    for block in product(((2, 3), (2, 2), (3, 3)), repeat=8):
        first, second = (0, 0), (4, 4)
        for gap, service in block:
            first = step(first, service, gap)
            second = step(second, service, gap)
        check(first == second, "agreement after the forcing block")

    # Coupling does not require an epoch with all servers empty.
    w = (0, 1)
    for _ in range(8):
        w = step(w, 3, 2)
        check(w == (0, 1), "negative control: no full idle epoch")


def check_stable_suffix():
    for size in (8, 16, 64, 256):
        services = (size, 1, 3, *([2] * size))
        work = (0, 0)
        last_zero = 0
        for index, service in enumerate(services):
            if work[0] == 0:
                last_zero = index
                at_zero = work
            work = step(work, service, 1)
        increments = tuple(s - 2 for s in services)
        suffix_bound = max(sum(increments[i:]) for i in range(len(increments) + 1))
        check(last_zero == 2 and at_zero == (0, size - 2), "last zero with large residual")
        check(sum(increments[last_zero:]) == 1, "negative control: last-zero suffix")
        check(suffix_bound == size - 2 == 2 * work[0], "replacement suffix")
        check(work[1] - work[0] == 1, "terminal spread")


def check_pinned_inputs():
    ordinary = success_no_old_mark = success_no_young_mark = Fraction(0)
    old_absent = Fraction(2, 3)
    for bits in product((0, 1), repeat=3):
        weight = Fraction(2 ** (3 - sum(bits)), 27)
        work = (0,)
        for bit in bits:
            work = step(work, 3 * bit, 1)
        if work[0] > 1:
            ordinary += weight
            success_no_old_mark += old_absent * weight
            if not any(bits):
                success_no_young_mark += weight
    check(ordinary == Fraction(11, 27), "critical suffix probability")
    check(success_no_old_mark / old_absent == ordinary, "exclude only older marks")
    check(success_no_young_mark == 0, "negative control: excluding younger marks")

    # The designated service of size 30 is at age 40. Observe at age 2.
    for wait, expected in ((2, 0), (9, 1)):
        work = step((wait, wait), 30, 1)
        for _ in range(37):
            work = step(work, 0, 1)
        check(work[-1] == expected, "time-to-cutoff bound includes the start delay")


def check_transition_constants():
    # Put y = log(u)/log(x). The intermediate integral is the integral
    # of y**a over [1, 2]. For the long term, use the primitive on [0, 1]
    # for the truncated variance, times 2 for the variance and 2**a
    # for the tail evaluated at T.
    for a, expected in ((0, (1, 2)), (1, (Fraction(3, 2), 2))):
        primitive = lambda y: Fraction(y ** (a + 1), a + 1)
        coefficients = (primitive(2) - primitive(1), 2 * 2**a * primitive(1))
        check(coefficients == expected, "separate quadratic age coefficients")
        check(sum(coefficients) != coefficients[0], "negative control: omit critical age term")
        check(sum(coefficients) != coefficients[1], "negative control: omit intermediate term")

    for m, alpha, expected in ((2, Fraction(7, 4), Fraction(3, 8)), (2, 2, 1), (1, 3, 0)):
        beta = alpha - 1
        gap = min(alpha, 2) * m * beta - (m + 1) * beta
        check(gap == expected, "compare the long-age and fluid exponents")


if __name__ == "__main__":
    check_rank_and_floor()
    check_saturation()
    check_coupling()
    print("PASS: rank deletion, floor correction, saturation, 6561 forcing blocks")
    check_stable_suffix()
    print("PASS: replacement suffix at four large-service sizes")
    check_pinned_inputs()
    print("PASS: fixed-tuple suffix law and delayed expiration controls")
    check_transition_constants()
    print("PASS: separate quadratic constants and exponent comparisons")
