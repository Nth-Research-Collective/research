#!/usr/bin/env python3
"""Exact stdlib verifier for the counter-pair lemma and local queue gadgets.

Checks:
1. Rational affine-cone inequalities, boundary arithmetic, and nominal loads.
2. Complete finite truth tables for NOR, NOT, unary fan-out, detector, and
   offset selectors (including absent inputs).
3. Empty setup under both simultaneous-event rules.
4. Run-rule lemma transitions across all n <= 100 and high-n tie boundaries
   (up to n = 1000) for all (p, q) in {1, 2, 3}^2 under both event rules,
   including explicit tie-delay controls and strict arrival-before-dispatch
   checks for every H job.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import product

# --- Part 1: exact rational inequalities and gadget truth tables ---

T_RAT, PERIOD_RAT = 9, 18
E_RAT, HALF_RAT = F(1, 100), F(1, 2)
EMAX = E_RAT / 10
CHOICES = (1, 2, 3)
P_DUR, Q_DUR, H_DUR, L_DUR = 5, 2, 1, E_RAT


def affine_cone(fn):
    """Certify fn(x, y) >= 0 for all x, y >= 0 when fn is affine."""
    c = fn(0, 0)
    assert min(c, fn(1, 0) - c, fn(0, 1) - c) >= 0


def check_windows():
    assert P_DUR + Q_DUR + H_DUR + L_DUR == T_RAT * F(89, 100)
    assert P_DUR + Q_DUR + 2 * H_DUR == T_RAT
    assert 7 + Q_DUR == T_RAT and HALF_RAT < 7
    assert T_RAT - 1 == 8 and HALF_RAT + Q_DUR < T_RAT
    assert 2 * EMAX < E_RAT and F(21, 10) * EMAX < E_RAT
    assert F(21, 10) * EMAX / T_RAT < F(89, 100)
    assert 10 / F(PERIOD_RAT) < F(89, 100)
    for p, q in product(CHOICES, repeat=2):
        assert P_DUR - p > HALF_RAT and P_DUR - p + 2 * Q_DUR == T_RAT - p
        assert P_DUR - q > HALF_RAT and P_DUR - q + Q_DUR == 7 - q
        assert P_DUR + HALF_RAT < T_RAT - q and (T_RAT - q) - (7 - q) == 2
        for a in (P_DUR - q + Q_DUR, T_RAT - q, P_DUR + HALF_RAT, HALF_RAT):
            assert (a / E_RAT).denominator == 1
        assert 50 * E_RAT == HALF_RAT and HALF_RAT + 2 * EMAX < T_RAT - p
        assert (7 - q) + HALF_RAT + E_RAT + 2 * EMAX <= 6 + HALF_RAT + E_RAT + 2 * EMAX < 8
        affine_cone(lambda x, y: (p - 1 + x) + 1 - p)
        assert 50 >= p

        def slack(x, y, delta, arm):
            j = 1 + x
            n = j + p - 1 + y
            d_bound = (n + j + delta, 50 * (j + delta))[arm]
            u = p + 2 * (j - 1)
            return d_bound - (u + 1 + delta)

        for delta, arm in product(range(2), repeat=2):
            affine_cone(lambda x, y: slack(x, y, delta, arm))
        for n in (p - 1, p):
            m = n + 2 - p
            assert p + 2 * (m - 1) == n + m
            assert m + 2 - q == m + (2 - q)
        # Terminal reset for m >= 2: 2m + p - 3 <= 50(m - 1)
        affine_cone(lambda x, y: 50 * (1 + x) - (2 * (2 + x) + p - 3))
        assert T_RAT - (T_RAT - q) == q
    assert 0 + 2 - 1 == 1
    for v in (0, 1):
        assert 1 + v + 2 - 2 == 1 + v
        assert 1 + v + 2 - 1 == 1 + (v + 1)
        if v:
            assert 1 + v + 2 - 3 == 1 + (v - 1)
    print("PASS affine cone inequalities, boundary arithmetic, and nominal loads")


def priority_single(jobs):
    """Exact single-station nonpreemptive priority schedule."""
    out = {}
    now = min(a for a, _, _ in jobs)
    todo = list(jobs)
    while todo:
        now = max(now, min(a for a, _, _ in todo))
        job = min((x for x in todo if x[0] <= now), key=lambda x: x[1])
        todo.remove(job)
        a, idx, dur = job
        assert dur > 0 and idx not in out
        out[idx] = (now, now + dur)
        now += dur
    return out


def check_logic_and_releases():
    d = F(1, 10)
    for k in (1, 2):
        for bits in product((None, 0, 1), repeat=k):
            jobs = [(HALF_RAT, 0, d)]
            for idx, bit in enumerate(bits, 1):
                if bit is not None:
                    jobs.append((1 - bit, idx, F(3, 2)))
            times = priority_single(jobs)
            assert times[0][1] == F(6, 10) + int(any(bits))
            if k == 1 and bits[0] is not None:
                assert times[1] == (1 - bits[0], 1 - bits[0] + F(3, 2))
            assert max(end for _, end in times.values()) < 5
    for bit in (0, 1):
        times = priority_single([(1, 1, d)] + ([(0, 0, 2)] if bit else []))
        assert times[1][1] == F(11, 10) + bit
        if bit:
            assert times[0] == (0, 2)
    assert F(31, 10) * EMAX < 10
    assert E_RAT + F(21, 10) * EMAX < F(2, 100)
    assert F(3, 100) < HALF_RAT - F(6, 10) * EMAX
    assert T_RAT + F(2, 100) < 10
    assert 5 > F(31, 10) and F(2, 100) + F(1, 100) == F(3, 100)

    for offsets, base, slope in (
        ((6, 7, 8, T_RAT + HALF_RAT), F(13, 2), F(16, 10)),
        ((HALF_RAT, T_RAT + HALF_RAT), F(9), F(6, 10)),
    ):
        r0 = offsets[0]
        assert min(r - r0 for r in offsets[1:]) > EMAX
        assert base + slope * EMAX + EMAX < 10
        for r in offsets:
            for eps in (EMAX, EMAX / 2):
                d_s = eps / 10
                a = r0 - d_s - eps / 2
                jobs = [(r0 - d_s, 0, d_s)]
                for idx, s in enumerate(offsets[1:], 1):
                    jobs.append((a + (0 if s == r else eps), idx, s - r0 + eps / 2))
                assert sum(j[2] for j in jobs) == base + slope * eps
                out = priority_single(jobs)
                assert out[0][1] == r
                assert max(z for _, z in out.values()) < a + PERIOD_RAT
    print("PASS NOR, NOT, fan-out, detector, and offset-selector truth tables")


# --- Part 2: discrete-event pair simulation under both event rules ---

T = 10_000
E = 100
FRAME = 9 * T
S_DUR = (5 * T, 2 * T, T, E)
P, Q, H, L = range(4)


def simulate_pair(m, old_waiters_first, arrivals, waiting, active):
    """Simulate a counter pair for m frames; stop after completions at m*FRAME."""
    events = sorted(arrivals)
    scheduled = set(events)
    dispatch = defaultdict(list)
    h_arrivals = []
    completed = Counter()
    until = m * FRAME

    def book(t, message=None):
        if t not in scheduled:
            heappush(events, t)
            scheduled.add(t)
        if message is not None:
            arrivals[t].append(message)

    def start(t):
        for side in (0, 1):
            if active[side] is None:
                for kind, count in enumerate(waiting[side]):
                    if count:
                        waiting[side][kind] -= 1
                        finish = t + S_DUR[kind]
                        active[side] = (kind, finish)
                        book(finish)
                        dispatch[side, kind].append(t)
                        break

    for job in active:
        if job is not None:
            book(job[1])
    book(until)
    while events:
        t = heappop(events)
        for side, job in enumerate(active):
            if job is not None and job[1] == t:
                kind = job[0]
                active[side] = None
                completed[side, kind] += 1
                if kind == L:
                    book(t + 2, (1 - side, H))
        if t == until:
            break
        if old_waiters_first:
            start(t)
        for side, kind in arrivals[t]:
            waiting[side][kind] += 1
            if side == 0 and kind == H:
                h_arrivals.append(t)
        start(t)
    return dispatch, completed, h_arrivals


def check_run(n, p, q, old_waiters_first):
    m = n + 2 - p
    assert m >= 1
    arrivals = defaultdict(list)
    for j in range(m):
        f = FRAME * j
        arrivals[f].extend(((0, L), (1, L)))
        arrivals[f + T // 2].extend(((0, Q), (0, Q) if j == 0 else (0, P)))
        arrivals[f + (9 - q) * T].append((1, P))
        arrivals[f + T // 2].append((1, P if j == 0 else Q))
    waiting = [[0] * 4, [0, 0, 0, n]]
    active = [(P, (5 - p) * T), None]
    starts, done, h_arrivals = simulate_pair(m, old_waiters_first, arrivals, waiting, active)

    assert not starts[0, L]
    assert not starts[1, H]
    assert starts[1, L][0] == 0
    assert all(t % E == 0 for t in starts[1, L])
    assert not any(t % FRAME == 0 for t in starts[1, L][1:])

    # Verify every P release at sender B has delay in [0, E], and terminal P is exact.
    p_starts = starts[1, P]
    assert len(p_starts) == m + 1
    assert T // 2 <= p_starts[0] <= T // 2 + E
    for j in range(m):
        due = FRAME * j + (9 - q) * T
        assert due <= p_starts[j + 1] <= due + E
    assert p_starts[-1] == FRAME * (m - 1) + (9 - q) * T

    # Verify strict arrival-before-dispatch for every H job at receiver A.
    h_starts = starts[0, H]
    assert len(h_arrivals) == len(h_starts) == n + m
    for arr_t, start_t in zip(h_arrivals, h_starts):
        assert arr_t < start_t, (n, p, q, arr_t, start_t)

    assert waiting == [[0, 0, 0, m], [0, 0, 0, 0]]
    assert active == [None, (P, m * FRAME + (5 - q) * T)]
    assert done[0, H] == done[1, L] == n + m
    return p_starts[0]


def check_setup(q, old_waiters_first):
    arrivals = defaultdict(
        list,
        {0: [(0, L), (1, L)], T // 2: [(1, Q)], (9 - q) * T: [(0, P)]},
    )
    waiting = [[0] * 4 for _ in range(2)]
    active = [None, None]
    _, done, _ = simulate_pair(1, old_waiters_first, arrivals, waiting, active)
    assert waiting == [[0] * 4 for _ in range(2)]
    assert active == [(P, FRAME + (5 - q) * T), None]
    assert done[0, H] == done[1, H] == 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=100)
    args = parser.parse_args()

    check_windows()
    check_logic_and_releases()

    for policy in (False, True):
        check_setup(1, policy)

    # Tie-delay control: n=50, p=1, q=3 splits arrivals-first (0.50) vs old-waiters-first (0.51).
    assert check_run(49, 1, 3, True) == T // 2
    assert check_run(50, 1, 3, False) == T // 2
    assert check_run(50, 1, 3, True) == T // 2 + E

    n_values = list(range(args.max_n + 1)) + [148, 149, 150, 151, 198, 199, 200, 201, 249, 250, 251, 300, 500, 1000]
    n_values = sorted(set(n_values))
    count = 0
    for n, p, q, policy in product(n_values, CHOICES, CHOICES, (False, True)):
        if n >= p - 1:
            check_run(n, p, q, policy)
            count += 1
    print(f"PASS empty setup under both orders and {count} run-rule runs (n up to {max(n_values)})")
    print("PASS tie control: n=50, p=1, q=3 starts pending P at 0.50 (arrivals-first) vs 0.51 (old-waiters-first)")


if __name__ == "__main__":
    main()
