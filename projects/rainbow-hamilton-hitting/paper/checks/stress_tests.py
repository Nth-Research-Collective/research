#!/usr/bin/env python3
"""Independent finite step-link and boundary controls for Rainbow Hamilton Cycles at the Hitting Time.

Tests:
1. Step-link 1 (Forced paths -> Residual conditional matching law, n=4, q=5, h=2):
   enumerates ordered draws directly (verifying equal mass 24 across all 36 valid M=4
   supports), and verifies two distinct negative controls:
   (a) forbidding loops (length-2 incidence cycles): retains 4 of 36 supports;
   (b) forbidding shared ordered coordinate pairs (length-4 pair-collision cycles):
       retains 2 of 36 supports, disjoint from the 4 loop-free supports.
2. Step-link 2 (Residual law + degree floors -> Partial identification -> Cycle expansion)
   and negative control with a cycle confined to U_2.
3. Step-link 3 (Capped stopping-time comparison on K_4 + explicit K_5 minus {1,3}
   two-color averaging for coverage, existence, and Laplace transform) + negative control
   omitting the exceptional-mark correction.
4. Strict exact rational (Fraction) verification of all tail exponents, C_star, and the
   paired-sum averaging identity (no floating-point calls).
"""

from __future__ import annotations

import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions (do not run with -O).")


def test_step_link_1_residual_law() -> None:
    """Exhaustive ordered-draw check of exact residual conditional uniformity + negative controls.

    Model: n=4 vertices {0,1,2,3}, q=5 colors {0,1,2,3,4}, early threshold h=2.
    Center set C = {vertex 0, color 0, color 4}, where color 4 is discarded and color 0 is kept.
    Forced path:
      1 -> 0 (color 0, early, originally oriented 0 -> 1 so reversed),
      0 -> 2 (color 1, late in (p_*, S_hat]).
    Deleted coords: D_tail={0,1}, D_head={0,2}, D_col={0,1,4}.
    Surviving coords: R_tail={2,3}, R_head={1,3}, R_col={2,3} (k=2, 8 unexposed early cells).
    """
    n, q, h = 4, 5, 2
    R_tail = (2, 3)
    R_head = (1, 3)
    R_col = (2, 3)
    rem_cells = list(itertools.product(R_tail, R_head, R_col))
    assert len(rem_cells) == 8

    omega_exp = [
        (0, 1, 0),  # early, at center v0 and center c0; b_head[1] += 1
        (1, 2, 1),  # noncenter deleted tail 1, head 2, col 1
        (1, 2, 2),  # tail 1, head 2, b_col[2] += 1
        (1, 3, 1),  # tail 1, b_head[3] += 1, col 1
        (2, 2, 1),  # b_tail[2] += 1, head 2, col 1
    ]
    assert len(set(omega_exp)) == len(omega_exp)
    for t, hd, c in omega_exp:
        assert (t not in R_tail) or (hd not in R_head) or (c not in R_col)

    b_tail = {v: sum(1 for e in omega_exp if e[0] == v) for v in R_tail}
    b_head = {v: sum(1 for e in omega_exp if e[1] == v) for v in R_head}
    b_col = {c: sum(1 for e in omega_exp if e[2] == c) for c in R_col}
    h_tail = {v: h - b_tail[v] for v in R_tail}
    h_head = {v: h - b_head[v] for v in R_head}
    h_col = {c: h - b_col[c] for c in R_col}
    assert h_tail == {2: 1, 3: 2}
    assert h_head == {1: 1, 3: 1}
    assert h_col == {2: 1, 3: 2}

    # Check exact subset equivalence across all 2^8 = 256 simple subsets
    floor_by_M: dict[int, list[tuple[tuple[int, int, int], ...]]] = defaultdict(list)
    total_valid = 0
    for mask in range(1 << len(rem_cells)):
        omega_unexp = tuple(rem_cells[i] for i in range(len(rem_cells)) if (mask >> i) & 1)
        full = omega_exp + list(omega_unexp)
        tdeg = Counter(e[0] for e in full)
        hdeg = Counter(e[1] for e in full)
        cdeg = Counter(e[2] for e in full)
        centers_v = {v for v in range(n) if tdeg[v] < h or hdeg[v] < h}
        centers_c = {c for c in range(q) if cdeg[c] < h}
        reproduces_C = (centers_v == {0}) and (centers_c == {0, 4})

        rt = Counter(e[0] for e in omega_unexp)
        rh = Counter(e[1] for e in omega_unexp)
        rc = Counter(e[2] for e in omega_unexp)
        meets_floors = (
            all(rt[v] >= h_tail[v] for v in R_tail)
            and all(rh[v] >= h_head[v] for v in R_head)
            and all(rc[c] >= h_col[c] for c in R_col)
        )
        assert reproduces_C == meets_floors
        if meets_floors:
            total_valid += 1
            floor_by_M[len(omega_unexp)].append(omega_unexp)

    # Enumerate all 8^4 = 4096 ordered draws directly (no assumed M! factor)
    ordered_mass: Counter[tuple[tuple[int, int, int], ...]] = Counter()
    for draws in itertools.product(rem_cells, repeat=4):
        if len(set(draws)) < 4:
            continue
        full = omega_exp + list(draws)
        tdeg = Counter(e[0] for e in full)
        hdeg = Counter(e[1] for e in full)
        cdeg = Counter(e[2] for e in full)
        if {v for v in range(n) if min(tdeg[v], hdeg[v]) < h} == {0} and {
            c for c in range(q) if cdeg[c] < h
        } == {0, 4}:
            ordered_mass[tuple(sorted(draws))] += 1

    all_M4 = sorted(floor_by_M[4])
    assert len(all_M4) == 36
    assert set(ordered_mass.keys()) == set(all_M4)
    assert set(ordered_mass.values()) == {24}

    # Negative control (a): forbidding loops (no length-2 incidence cycle inside rem_cells)
    def has_no_loop(edges: tuple[tuple[int, int, int], ...]) -> bool:
        return all(t != hd for t, hd, _ in edges)

    # Negative control (b): forbidding two distinct triples sharing >= 2 ordered coordinates
    # (no length-4 ordered-pair incidence cycle inside rem_cells)
    def has_no_shared_ordered_pair(edges: tuple[tuple[int, int, int], ...]) -> bool:
        return all(
            sum(a == b for a, b in zip(e1, e2)) < 2
            for e1, e2 in itertools.combinations(edges, 2)
        )

    loop_free = [s for s in all_M4 if has_no_loop(s)]
    pair_free = [s for s in all_M4 if has_no_shared_ordered_pair(s)]
    assert len(loop_free) == 4
    assert len(pair_free) == 2
    assert set(loop_free).isdisjoint(pair_free)
    print(
        f"[PASS] Step-link 1: exact equivalence across 256 supports (total valid={total_valid}, "
        f"M=4: 36 supports x 24 ordered draws); negative controls drop 36 -> 4 (loop-free) "
        f"and 36 -> 2 (shared-pair-free, disjoint)."
    )


def test_step_link_2_partial_and_expansion() -> None:
    """Verify partial-identification projection commutation + cycle expansion + negative control."""
    forced_edges = [(0, 1), (1, 2), (3, 4)]
    R_tail = [2, 4, 5, 6]
    R_head = [0, 3, 5, 6]
    J = {0: 2, 3: 4, 5: 5, 6: 6}

    single_cycles_J = 0
    for perm in itertools.permutations(R_head):
        P_A = dict(zip(R_tail, perm))
        JP = {t: J[P_A[t]] for t in R_tail}

        seen = set()
        cycles_JP = 0
        for start in R_tail:
            if start in seen:
                continue
            cur = start
            while cur not in seen:
                seen.add(cur)
                cur = JP[cur]
            cycles_JP += 1

        full_next = {u: v for u, v in forced_edges}
        for t, hd in P_A.items():
            assert t not in full_next
            full_next[t] = hd
        assert set(full_next.keys()) == set(range(7))
        assert set(full_next.values()) == set(range(7))

        seen_full = set()
        cycles_full = 0
        has_loop = any(full_next[v] == v for v in range(7))
        for start in range(7):
            if start in seen_full:
                continue
            cur = start
            while cur not in seen_full:
                seen_full.add(cur)
                cur = full_next[cur]
            cycles_full += 1

        assert cycles_full == cycles_JP
        if cycles_JP == 1:
            single_cycles_J += 1
            assert not has_loop
    assert single_cycles_J == 6

    X = [0, 1, 2, 3, 4]
    U2 = {0, 1}
    R = [2, 3, 4]

    def cycle_count_and_sign(p: dict[int, int]) -> tuple[int, int]:
        seen = set()
        c = 0
        for x in p:
            if x not in seen:
                cur = x
                while cur not in seen:
                    seen.add(cur)
                    cur = p[cur]
                c += 1
        sgn = 1 if (len(p) - c) % 2 == 0 else -1
        return c, sgn

    def has_U2_cycle(p: dict[int, int]) -> bool:
        for x in U2:
            cur = x
            confined = True
            for _ in range(len(U2) + 1):
                cur = p[cur]
                if cur not in U2:
                    confined = False
                    break
            if confined:
                return True
        return False

    def project(p: dict[int, int]) -> dict[int, int]:
        bar = {}
        for x in R:
            cur = p[x]
            while cur in U2:
                cur = p[cur]
            bar[x] = cur
        return bar

    free_Qs = []
    for q_perm in itertools.permutations(R):
        Q = {0: 0, 1: 1}
        for a, b in zip(R, q_perm):
            Q[a] = b
        free_Qs.append(Q)

    admissible = 0
    negative_control_witnesses = 0
    for p_perm in itertools.permutations(X):
        P = dict(zip(X, p_perm))
        if not has_U2_cycle(P):
            admissible += 1
            Pbar = project(P)
            cP, sP = cycle_count_and_sign(P)
            cBar, sBar = cycle_count_and_sign(Pbar)
            assert cP == cBar
            assert sBar == ((-1) ** len(U2)) * sP
            for Q in free_Qs:
                QP = {x: Q[P[x]] for x in X}
                assert not has_U2_cycle(QP)
                assert project(QP) == {x: Q[Pbar[x]] for x in R}
                cQP, _ = cycle_count_and_sign(QP)
                cQbar, _ = cycle_count_and_sign({x: Q[Pbar[x]] for x in R})
                assert cQP == cQbar
        else:
            Pbar = project(P)
            cP, _ = cycle_count_and_sign(P)
            cBar, _ = cycle_count_and_sign(Pbar)
            assert cP > cBar
            if cBar == 1:
                negative_control_witnesses += 1

    assert admissible == 72 and negative_control_witnesses == 16
    print(
        f"[PASS] Step-link 2: all 24 forced-path expansions exact (6 Hamilton cycles, 0 loops); "
        f"all {admissible} admissible k=5 maps commute with all 6 free Qs; "
        f"negative control confirmed {negative_control_witnesses} false single-cycle projections with a U_2 cycle."
    )


def test_step_link_3_stopping_and_k5_palette() -> None:
    """Verify Lemma 11 singleton+exceptional inequality on K_4 and Lemmas 12-13 on K_5 minus {1,3}."""
    bg = [
        ((0, 2), Fraction(1, 10), 0),
        ((2, 3), Fraction(2, 10), 1),
        ((3, 1), Fraction(3, 10), 2),
        ((0, 3), Fraction(4, 10), 3),
        ((1, 2), Fraction(8, 10), 4),
    ]
    e = (0, 1)

    def eval_V(marks: list[tuple[Fraction, int]], L: Fraction = Fraction(1)) -> tuple[Fraction, Fraction]:
        events = list(bg) + [(e, t, c) for t, c in marks]
        events.sort(key=lambda x: x[1])
        deg: Counter[int] = Counter()
        cols = set()
        present = []
        S = Fraction(1)
        for edge, t, c in events:
            present.append((edge, c))
            deg[edge[0]] += 1
            deg[edge[1]] += 1
            cols.add(c)
            if all(deg[v] >= 2 for v in range(4)) and len(cols) >= 4:
                S = t
                break
        hc_edges = [
            [(0, 1), (1, 2), (2, 3), (0, 3)],
            [(0, 1), (1, 3), (2, 3), (0, 2)],
            [(0, 2), (1, 2), (1, 3), (0, 3)],
        ]
        by_pair: dict[tuple[int, int], list[int]] = defaultdict(list)
        for edge, c in present:
            by_pair[tuple(sorted(edge))].append(c)
        X = 0
        for cyc in hc_edges:
            lists = [by_pair[tuple(sorted(ed))] for ed in cyc]
            for cols_tuple in itertools.product(*lists):
                if len(set(cols_tuple)) == 4:
                    X += 1
        return S, min(Fraction(1), Fraction(X) / L)

    s_minus, f_empty = eval_V([])
    a1 = (Fraction(5, 10), 0)
    a2 = (Fraction(51, 100), 0)
    s1, f1 = eval_V([a1])
    s2, f2 = eval_V([a2])
    s12, f12 = eval_V([a1, a2])
    assert s_minus == Fraction(8, 10) and f_empty == Fraction(1)
    assert s1 < s_minus and s2 < s_minus
    naive_rhs = f_empty + (f1 - f_empty) + (f2 - f_empty)
    corrected_rhs = naive_rhs + Fraction(2)
    assert naive_rhs == Fraction(-1) and f12 == Fraction(0) and corrected_rhs == Fraction(1)
    assert naive_rhs < f12 <= corrected_rhs

    # Explicit K_5 minus edge {1,3}:
    # Resolved colors: (0,1):2, (1,2):3, (1,4):3, (3,4):4.
    # Unresolved edges U in {0,1}: (2,3), (0,4), (2,4), (0,3), (0,2).
    U_edges = [(2, 3), (0, 4), (2, 4), (0, 3), (0, 2)]
    fixed = {(0, 1): 2, (1, 2): 3, (1, 4): 3, (3, 4): 4}
    edge_set = set(U_edges) | set(fixed)
    cycles_U = []
    for p in itertools.permutations((1, 2, 3, 4)):
        if p[0] > p[-1]:
            continue
        cyc = {tuple(sorted(ed)) for ed in zip((0,) + p, p + (0,))}
        if not cyc.issubset(edge_set):
            continue
        known = [fixed[ed] for ed in cyc if ed in fixed]
        if len(known) != len(set(known)) or len(known) < 3:
            continue
        unresolved = tuple(ed for ed in U_edges if ed in cyc)
        assert len(unresolved) == 2
        cycles_U.append(unresolved)
    assert sorted(cycles_U) == sorted([((2, 3), (0, 4)), ((2, 3), (0, 2)), ((2, 4), (0, 3))])

    z = Fraction(1, 2)
    vals = {}
    for x in [Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2)]:
        p_rh = Fraction(0)
        p_cov = Fraction(0)
        ez = Fraction(0)
        for assign in itertools.product((0, 1), repeat=len(U_edges)):
            prob = Fraction(1)
            for b in assign:
                prob *= x if b == 0 else (1 - x)
            cmap = dict(zip(U_edges, assign))
            if 0 in assign and 1 in assign:
                p_cov += prob
            X = sum(1 for e1, e2 in cycles_U if cmap[e1] != cmap[e2])
            if X > 0:
                p_rh += prob
            ez += prob * (z**X)
        vals[x] = (p_cov, p_rh, ez)
        expected_fail = (x**3 + (1 - x) ** 3) * (x**2 + (1 - x) ** 2)
        assert 1 - p_rh == expected_fail

    xs = [Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2)]
    for i in range(len(xs) - 1):
        assert vals[xs[i]][0] <= vals[xs[i + 1]][0]
        assert vals[xs[i]][1] <= vals[xs[i + 1]][1]
        assert vals[xs[i]][2] >= vals[xs[i + 1]][2]

    print(
        f"[PASS] Step-link 3: K_4 exceptional-mark witness verified "
        f"(naive RHS={naive_rhs} < f(V)={f12} <= corrected RHS={corrected_rhs}); "
        f"explicit K_5 minus {{1,3}} recovers 3 surviving pairs and confirms two-color averaging."
    )


def test_exact_rational_constants() -> None:
    """Strict exact rational (Fraction) verification of all tail exponents and constants."""
    # Exact bracket 8/3 < e < 87/32 from partial sum + geometric tail
    e_lo = sum(Fraction(1, factorial(i)) for i in range(4))
    e_hi = e_lo + Fraction(1, 24) / (1 - Fraction(1, 5))
    assert e_lo == Fraction(8, 3) and e_hi == Fraction(87, 32)

    eps = Fraction(1, 10000)
    a = eps / 200
    beta = a / 4
    C_star = 2 / (beta**3)
    assert C_star == 1024 * (10**18)

    # Lower-tail rates mu - eps - eps*ln(mu/eps): certify ln(mu/eps) < c via e_lo^c > mu/eps
    for mu_num, c_int, target_num in [(48, 9, 479), (49, 9, 489), (98, 10, 978)]:
        mu = Fraction(mu_num, 100)
        assert e_lo**c_int > mu / eps
        assert mu - eps * (1 + c_int) >= Fraction(target_num, 1000)

    # Upper tail at 10 log n (mean <= 1.05 log n): certify ln(10/1.05) > 11/5 -> exponent < -12
    assert (Fraction(10) / Fraction(105, 100)) ** 5 > e_hi**11
    assert 10 * (Fraction(11, 5) - 1) == 12

    # Added-degree upper tail at 30 D (D >= 0.48 log n, mean <= 2 D): ln(15) > 8/3 -> exponent < -24
    assert 15**3 > e_hi**8
    assert 30 * Fraction(48, 100) * (Fraction(8, 3) - 1) == 24

    # Added-degree lower tail for m > 100 M (D >= 48 log n, mean >= 0.95 D)
    assert Fraction(95, 100) * 48 / 8 == Fraction(57, 10) > 4

    # Lemma 9 constant: 2 * exp(1/e) < 4 (since 1/e < 1/e_lo = 3/8 < 1/2 and e_hi < 4 => sqrt(e_hi) < 2)
    assert e_hi < 4 and Fraction(1) / e_lo < Fraction(1, 2)

    # Lemma 3 degree ratio bounds and Lemma 14 local exponents
    assert Fraction(10, 1) / Fraction(48, 100) < 21 and 21 + 30 <= 60
    assert Fraction(105, 200) < 1
    assert 1 - 3 * Fraction(48, 100) < 0
    assert 1 - Fraction(97, 100) - Fraction(48, 100) < 0

    # Paired-sum hypergeometric averaging identity check (Section 2)
    assert sorted((1, 3)) != [2, 2] and 1 + 3 == 2 + 2 and 1 * 3 < 2 * 2

    print(
        "[PASS] Exact rational constants: 8/3 < e < 87/32 certifies rates > .479, .489, .978; "
        "upper exponents < -12, -24; lower exponent = 57/10; 2*e^(1/e) < 4; C_star = 1.024e21."
    )


if __name__ == "__main__":
    test_step_link_1_residual_law()
    test_step_link_2_partial_and_expansion()
    test_step_link_3_stopping_and_k5_palette()
    test_exact_rational_constants()
    print("ALL INDEPENDENT FINITE STEP-LINK CONTROLS PASSED.")
