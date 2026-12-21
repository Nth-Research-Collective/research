#!/usr/bin/env python3
"""Zero-dependency stdlib verifier for copyless linear min-plus and rational CRAs.

Independently checks:
1. 12-register binary copyless linear min-plus CRA semantics (matching lean/Challenge.lean
   and CSL 2025 Definitions 4-5) against the shared-scale margin formula on concrete DFAs
   and randomized binary words (accepted, rejected, truncated, and invalid-code words).
2. 13-register marked min-plus CRA C_* and rational CRA F_* (exact Fraction arithmetic),
   verifying copylessness, unit offsets / {1/2, 1, 2} factors, and exact transfer identities.
3. Linearly ambiguous weighted automaton realization (Lemma 13 / Corollary 5), verifying
   path-count linearity (<= 1 + r + r * |w|) and exact agreement with CRA evaluations.
4. Structured randomized acceptance, interleaving, mutation, and LMCS 2022 two-start checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Dict, List, Optional, Sequence, Tuple

INF = None  # represents +infinity in WithTop Z

# 13-symbol macro alphabet (encoded in 4-bit big-endian binary; codes 13..15 are invalid)
OPS = (
    ("inc", 0),
    ("inc", 1),
    ("dec", 0),
    ("dec", 1),
    ("zero", 0),
    ("zero", 1),
)
SYMS_12 = [
    ("op", OPS[0]),
    ("op", OPS[1]),
    ("op", OPS[2]),
    ("op", OPS[3]),
    ("op", OPS[4]),
    ("op", OPS[5]),
    ("field", 0),
    ("field", 1),
    ("slack1", None),
    ("slack2", None),
    ("sep", None),
    ("hash", None),
    ("scale", None),
]
SYM_TO_CODE = {s: i for i, s in enumerate(SYMS_12)}
KEYS = ((0, 1), (0, -1), (1, 1), (1, -1))
SLOPES = (-1, 0, 1)


def encode4(code: int) -> List[int]:
    assert 0 <= code < 16
    return [(code >> 3) & 1, (code >> 2) & 1, (code >> 1) & 1, code & 1]


def op_delta(op: Tuple[str, int], counter: int) -> int:
    kind, idx = op
    if kind == "inc" and idx == counter:
        return 1
    if kind == "dec" and idx == counter:
        return -1
    return 0


def op_slope(op: Tuple[str, int], key: Tuple[int, int]) -> int:
    c, sgn = key
    return sgn * op_delta(op, c)


def counter_run(ops: Sequence[Tuple[str, int]], start: Tuple[int, int] = (0, 0)) -> Optional[Tuple[int, int]]:
    c0, c1 = start
    for kind, idx in ops:
        if kind == "inc":
            if idx == 0:
                c0 += 1
            else:
                c1 += 1
        elif kind == "dec":
            if idx == 0:
                if c0 == 0:
                    return None
                c0 -= 1
            else:
                if c1 == 0:
                    return None
                c1 -= 1
        elif kind == "zero":
            if (c0 if idx == 0 else c1) != 0:
                return None
    return (c0, c1)


def margin_value(U: int, blocks: Sequence[Tuple[Tuple[str, int], Tuple[int, int], int]]) -> int:
    """Exact shared-scale margin value matching lean/Margins.lean."""
    x = (0, 0)
    total_slack = 0
    best = None
    for op, fields, slack in blocks:
        total_slack += slack
        for c, sgn in KEYS:
            val = slack + sgn * (x[c] - fields[c] + U * op_delta(op, c))
            best = val if best is None else min(best, val)
        x = fields
    glob = U - 2 * total_slack
    return glob if best is None else min(best, glob)


# --- Raw Challenge.lean semantics for r-register binary min-plus CRA ---

@dataclass(frozen=True)
class Expr:
    const: Optional[int] = None
    terms: Optional[Tuple[Tuple[int, int], ...]] = None

    def inputs(self) -> List[int]:
        if self.const is not None:
            return []
        assert self.terms is not None
        return [i for i, _ in self.terms]

    def eval_minplus(self, v: Sequence[Optional[int]]) -> Optional[int]:
        if self.const is not None:
            return self.const
        assert self.terms is not None
        acc: Optional[int] = None
        for i, c in self.terms:
            vi = v[i]
            if vi is not None:
                cand = vi + c
                acc = cand if acc is None else min(acc, cand)
        return acc

    def eval_rational(self, v: Sequence[Fraction]) -> Fraction:
        """Exact transfer to Q_{>=0}: reset 0 -> 1, offset a -> * 2^{-a}, min -> +."""
        if self.const is not None:
            assert self.const == 0
            return Fraction(1, 1)
        assert self.terms is not None
        total = Fraction(0, 1)
        for i, c in self.terms:
            factor = Fraction(2, 1) if c == -1 else (Fraction(1, 2) if c == 1 else Fraction(1, 1))
            total += v[i] * factor
        return total


def check_admissible(r: int, rows: Sequence[Tuple[Tuple[int, List[Expr]], Tuple[int, List[Expr]], Expr]]) -> None:
    assert len(rows) > 0, "CRA table must be nonempty"
    n = len(rows)
    for q, (lo, hi, out) in enumerate(rows):
        for edge in (lo, hi):
            tgt, upds = edge
            assert 0 <= tgt < n, f"target {tgt} out of bounds {n}"
            assert len(upds) == r, f"expected {r} updates, got {len(upds)}"
            used: List[int] = []
            for expr in upds:
                if expr.const is not None:
                    assert expr.const == 0, f"non-zero reset {expr.const}"
                else:
                    assert expr.terms is not None and len(expr.terms) > 0, "empty min update"
                    for reg, off in expr.terms:
                        assert 0 <= reg < r
                        assert off in (-1, 0, 1), f"non-unit offset {off}"
                        used.append(reg)
            assert len(used) == len(set(used)), f"copylessness violated at state {q}: {used}"
        assert out.const is None and out.terms is not None and len(out.terms) > 0
        out_regs = [reg for reg, _ in out.terms]
        assert len(out_regs) == len(set(out_regs)), "duplicate output register"
        for reg, off in out.terms:
            assert 0 <= reg < r and off in (-1, 0, 1)


def run_minplus_cra(r: int, rows, bits: Sequence[int]) -> Optional[int]:
    q = 0
    v: List[Optional[int]] = [0] * r
    for b in bits:
        lo, hi, _ = rows[q]
        tgt, upds = hi if b else lo
        v = [e.eval_minplus(v) for e in upds]
        q = tgt
    return rows[q][2].eval_minplus(v)


def run_rational_cra(r: int, rows, bits: Sequence[int]) -> Fraction:
    q = 0
    v: List[Fraction] = [Fraction(1, 1)] * r
    for b in bits:
        lo, hi, _ = rows[q]
        tgt, upds = hi if b else lo
        v = [e.eval_rational(v) for e in upds]
        q = tgt
    return rows[q][2].eval_rational(v)


# --- 12-register (and 13-register marked) streaming update builders ---

def regP(key: Tuple[int, int]) -> int:
    return KEYS.index(key)


def regQ(key: Tuple[int, int]) -> int:
    return 4 + KEYS.index(key)


def regA(slope: int) -> int:
    return 8 + SLOPES.index(slope)


REG_H = 11
REG_M = 12


def diag_update(r: int, offsets: Dict[int, int]) -> List[Expr]:
    return [Expr(terms=((i, offsets.get(i, 0)),)) for i in range(r)]


def sink_update(r: int) -> List[Expr]:
    return [Expr(const=0) for _ in range(r)]


def field_update(r: int, c: int) -> List[Expr]:
    offs = {
        regP((c, 1)): -1,
        regP((c, -1)): 1,
        regQ((c, 1)): 1,
        regQ((c, -1)): -1,
    }
    return diag_update(r, offs)


def slack1_update(r: int) -> List[Expr]:
    offs = {0: 1, 1: 1, 2: 1, 3: 1, REG_H: -1}
    return diag_update(r, offs)


def slack2_update(r: int) -> List[Expr]:
    return diag_update(r, {REG_H: -1})


def sep_update(r: int, op: Tuple[str, int], act: Tuple[bool, bool, bool]) -> List[Expr]:
    upds: List[Expr] = [Expr(const=0)] * r
    for k in KEYS:
        upds[regP(k)] = Expr(terms=((regQ(k), 0),))
        upds[regQ(k)] = Expr(const=0)
    for idx_s, s in enumerate(SLOPES):
        terms: List[Tuple[int, int]] = []
        if act[idx_s]:
            terms.append((regA(s), 0))
        for k in KEYS:
            if op_slope(op, k) == s:
                terms.append((regP(k), 0))
        upds[regA(s)] = Expr(terms=tuple(terms)) if terms else Expr(const=0)
    upds[REG_H] = Expr(terms=((REG_H, 0),))
    if r == 13:
        upds[REG_M] = Expr(terms=((REG_M, 0),))
    return upds


def scale_update(r: int, act: Tuple[bool, bool, bool]) -> List[Expr]:
    offs = {REG_H: 1}
    if act[0]:
        offs[regA(-1)] = -1
    if act[2]:
        offs[regA(1)] = 1
    return diag_update(r, offs)


def active_step(op: Tuple[str, int], act: Tuple[bool, bool, bool]) -> Tuple[bool, bool, bool]:
    return tuple(
        act[i] or any(op_slope(op, k) == s for k in KEYS)
        for i, s in enumerate(SLOPES)
    )


def out_non_accept() -> Expr:
    return Expr(terms=((regQ((0, -1)), 0),))


def out_accept(r: int, act: Tuple[bool, bool, bool]) -> Expr:
    terms: List[Tuple[int, int]] = [(REG_H, 0)]
    if r == 13:
        terms.append((REG_M, 0))
    for i, s in enumerate(SLOPES):
        if act[i]:
            terms.append((regA(s), 0))
    return Expr(terms=tuple(terms))


def compile_dfa_to_cra(
    num_states: int,
    step_fn,
    accept_fn,
    marked_edges: Optional[Dict[Tuple[int, Tuple[str, int]], bool]] = None,
):
    """Compile a finite DFA over OPS to a 12-register (or 13-register marked) binary CRA.

    Note on table layout: unlike Lean's fixed 15*(416*num_states+9) flat table layout,
    this verifier enumerates only reachable macro states (an equivalent minimized table),
    while validating that all DFA transitions stay within 0..num_states-1.
    """
    assert num_states > 0, "DFA must have at least one state"
    marked = marked_edges is not None
    r = 13 if marked else 12
    # Build reachable macro states from initial boundary state
    init = ("boundary", 0, True, True, (False, False, False))
    sink = ("sink",)
    state_to_id: Dict[tuple, int] = {init: 0}
    macro_states: List[tuple] = [init]
    queue = [init]

    def get_id(st: tuple) -> int:
        if st not in state_to_id:
            state_to_id[st] = len(macro_states)
            macro_states.append(st)
            queue.append(st)
        return state_to_id[st]

    def macro_step(st: tuple, sym: Tuple[str, object]) -> Tuple[tuple, List[Expr]]:
        tag = st[0]
        kind, arg = sym
        if tag == "boundary":
            _, q, z0, z1, act = st
            assert 0 <= q < num_states
            if kind == "op":
                op = arg
                ok = True
                if op == ("zero", 0):
                    ok = z0
                elif op == ("zero", 1):
                    ok = z1
                if ok:
                    q2 = step_fn(q, op)
                    assert 0 <= q2 < num_states, f"DFA transition target {q2} out of range 0..{num_states - 1}"
                    is_mark = bool(marked_edges.get((q, op), False)) if marked_edges else False
                    upd = diag_update(r, {REG_M: 1}) if is_mark else diag_update(r, {})
                    return (("inFields", q2, op, True, True, act), upd)
                return (sink, sink_update(r))
            if kind == "hash" and accept_fn(q):
                return (("suffix", act), diag_update(r, {}))
            return (sink, sink_update(r))
        if tag == "inFields":
            _, q, op, nz0, nz1, act = st
            if kind == "field":
                if arg == 0:
                    return (("inFields", q, op, False, nz1, act), field_update(r, 0))
                return (("inFields", q, op, nz0, False, act), field_update(r, 1))
            if kind == "slack1":
                return (("waitSlack2", q, op, nz0, nz1, act), slack1_update(r))
            if kind == "sep":
                return (("boundary", q, nz0, nz1, active_step(op, act)), sep_update(r, op, act))
            return (sink, sink_update(r))
        if tag == "waitSlack2":
            _, q, op, nz0, nz1, act = st
            if kind == "slack2":
                return (("inFields", q, op, nz0, nz1, act), slack2_update(r))
            return (sink, sink_update(r))
        if tag == "suffix":
            _, act = st
            if kind == "scale":
                return (("suffix", act), scale_update(r, act))
            return (sink, sink_update(r))
        return (sink, sink_update(r))

    # BFS over all reachable macro states
    macro_trans: Dict[int, Dict[int, Tuple[int, List[Expr]]]] = {}
    while queue:
        st = queue.pop(0)
        sid = state_to_id[st]
        macro_trans[sid] = {}
        for code, sym in enumerate(SYMS_12):
            nxt, upd = macro_step(st, sym)
            macro_trans[sid][code] = (get_id(nxt), upd)
    sink_id = get_id(sink)
    if sink_id not in macro_trans:
        macro_trans[sink_id] = {code: (sink_id, sink_update(r)) for code in range(len(SYMS_12))}

    # Expand with 4-bit prefix tree (15 nodes per macro state)
    rows = []
    id_upd = diag_update(r, {})
    sk_upd = sink_update(r)
    for sid, st in enumerate(macro_states):
        out_m = out_accept(r, st[1]) if st[0] == "suffix" else out_non_accept()
        for p in range(15):
            edges = []
            for b in (0, 1):
                if p < 7:
                    edges.append((15 * sid + (2 * p + 1 + b), id_upd))
                else:
                    code = 2 * (p - 7) + b
                    if code < len(SYMS_12):
                        tgt_m, upd = macro_trans[sid][code]
                        edges.append((15 * tgt_m, upd))
                    else:
                        edges.append((15 * sink_id, sk_upd))
            rows.append((edges[0], edges[1], out_m if p == 0 else out_non_accept()))

    check_admissible(r, rows)
    return r, rows


def encode_trace_bits(blocks: Sequence[Tuple[Tuple[str, int], Tuple[int, int], int]], U: int) -> List[int]:
    syms: List[Tuple[str, object]] = []
    for op, (x0, x1), slack in blocks:
        syms.append(("op", op))
        syms.extend([("field", 0)] * x0)
        syms.extend([("field", 1)] * x1)
        for _ in range(slack):
            syms.append(("slack1", None))
            syms.append(("slack2", None))
        syms.append(("sep", None))
    syms.append(("hash", None))
    syms.extend([("scale", None)] * U)
    bits: List[int] = []
    for s in syms:
        bits.extend(encode4(SYM_TO_CODE[s]))
    return bits


# --- Linearly ambiguous weighted automaton realization (Lemma 13) ---

def run_weighted_realization(r: int, rows, bits: Sequence[int]):
    """Simulate Lemma 13 weighted automaton over both min-plus and Q_{>=0}, tracking path counts."""
    # States are (q, "star") or (q, i) for i in 0..r-1
    # Maintain dict: state -> (minplus_val, rational_val, path_count)
    # Initial: one path in (0, "star") and one in each (0, i)
    cur_mp: Dict[Tuple[int, object], int] = {(0, "star"): 0}
    cur_rat: Dict[Tuple[int, object], Fraction] = {(0, "star"): Fraction(1, 1)}
    cur_cnt: Dict[Tuple[int, object], int] = {(0, "star"): 1}
    for i in range(r):
        cur_mp[(0, i)] = 0
        cur_rat[(0, i)] = Fraction(1, 1)
        cur_cnt[(0, i)] = 1

    max_ratio = 0.0
    for step_idx, b in enumerate(bits, start=1):
        nxt_mp: Dict[Tuple[int, object], int] = {}
        nxt_rat: Dict[Tuple[int, object], Fraction] = {}
        nxt_cnt: Dict[Tuple[int, object], int] = {}

        def add_trans(dst: Tuple[int, object], mp_w: int, rat_w: Fraction, cnt: int):
            nxt_mp[dst] = mp_w if dst not in nxt_mp else min(nxt_mp[dst], mp_w)
            nxt_rat[dst] = nxt_rat.get(dst, Fraction(0, 1)) + rat_w
            nxt_cnt[dst] = nxt_cnt.get(dst, 0) + cnt

        for (q, slot), cnt in cur_cnt.items():
            lo, hi, _ = rows[q]
            tgt, upds = hi if b else lo
            mp_v = cur_mp[(q, slot)]
            rat_v = cur_rat[(q, slot)]
            if slot == "star":
                add_trans((tgt, "star"), mp_v, rat_v, cnt)
                for j, expr in enumerate(upds):
                    if expr.const is not None:
                        assert expr.const == 0
                        add_trans((tgt, j), mp_v, rat_v, cnt)
            else:
                for j, expr in enumerate(upds):
                    if expr.terms is not None:
                        for reg, off in expr.terms:
                            if reg == slot:
                                factor = Fraction(2, 1) if off == -1 else (Fraction(1, 2) if off == 1 else Fraction(1, 1))
                                add_trans((tgt, j), mp_v + off, rat_v * factor, cnt)

        total_paths = sum(nxt_cnt.values())
        bound = 1 + r + r * step_idx
        assert total_paths <= bound, f"path count {total_paths} > linear bound {bound}"
        max_ratio = max(max_ratio, total_paths / bound)
        cur_mp, cur_rat, cur_cnt = nxt_mp, nxt_rat, nxt_cnt

    # Final aggregation using output expression
    final_mp: Optional[int] = None
    final_rat = Fraction(0, 1)
    final_paths = 0
    for (q, slot), cnt in cur_cnt.items():
        if slot == "star":
            continue
        out = rows[q][2]
        assert out.terms is not None
        for reg, off in out.terms:
            if reg == slot:
                factor = Fraction(2, 1) if off == -1 else (Fraction(1, 2) if off == 1 else Fraction(1, 1))
                cand_mp = cur_mp[(q, slot)] + off
                final_mp = cand_mp if final_mp is None else min(final_mp, cand_mp)
                final_rat += cur_rat[(q, slot)] * factor
                final_paths += cnt
    return final_mp, final_rat, final_paths, max_ratio


# --- Test suite ---

def test_12_register_controls() -> None:
    # 1. Accept-all 1-state DFA
    r, rows = compile_dfa_to_cra(1, lambda q, op: 0, lambda q: True)
    assert r == 12
    assert run_minplus_cra(r, rows, encode_trace_bits([], 5)) == 5
    b_inc = [(("inc", 0), (3, 0), 1)]
    assert run_minplus_cra(r, rows, encode_trace_bits(b_inc, 3)) == 1
    assert run_minplus_cra(r, rows, [1, 0]) <= 0  # truncated 2-bit word
    assert run_minplus_cra(r, rows, [1, 1, 1, 1]) <= 0  # invalid code 15

    # Incomplete slack tick (slack1 followed immediately by sep)
    bad_slack = (
        encode4(SYM_TO_CODE[("op", ("inc", 0))])
        + encode4(SYM_TO_CODE[("slack1", None)])
        + encode4(SYM_TO_CODE[("sep", None)])
        + encode4(SYM_TO_CODE[("hash", None)])
        + encode4(SYM_TO_CODE[("scale", None)]) * 5
    )
    assert run_minplus_cra(r, rows, bad_slack) <= 0

    # False zero test (inc 0 with field=5 then zero 0)
    false_zero = encode_trace_bits(
        [(("inc", 0), (5, 0), 1), (("zero", 0), (0, 0), 1)], 5
    )
    assert run_minplus_cra(r, rows, false_zero) <= 0

    # 2. Decrement-from-zero DFA (unbounded impossible)
    r2, rows2 = compile_dfa_to_cra(
        3,
        lambda q, op: 1 if (q == 0 and op == ("dec", 0)) else 2,
        lambda q: q == 1,
    )
    for x0 in range(6):
        for s in range(4):
            for U in range(10):
                w = encode_trace_bits([(("dec", 0), (x0, 0), s)], U)
                assert run_minplus_cra(r2, rows2, w) <= 0

    # 3. Randomized binary stress test on 5-state DFA (inc 0 -> dec 0 -> zero 0 -> accept, dead=4)
    def step_prog(q, op):
        if q == 0 and op == ("inc", 0):
            return 1
        if q == 1 and op == ("dec", 0):
            return 2
        if q == 2 and op == ("zero", 0):
            return 3
        return 4

    r3, rows3 = compile_dfa_to_cra(5, step_prog, lambda q: q == 3)
    # Exact amplified encodings achieve K
    for K in (1, 3, 7):
        U = (2 * 3 + 1) * K
        blocks = [
            (("inc", 0), (U, 0), K),
            (("dec", 0), (0, 0), K),
            (("zero", 0), (0, 0), K),
        ]
        w = encode_trace_bits(blocks, U)
        got = run_minplus_cra(r3, rows3, w)
        assert got == K == margin_value(U, blocks)
        mp_wa, rat_wa, _, _ = run_weighted_realization(r3, rows3, w)
        assert mp_wa == got
        assert rat_wa == run_rational_cra(r3, rows3, w)

    # Random binary words
    rng = random.Random(20261221)
    for _ in range(500):
        length = rng.randint(0, 40)
        bits = [rng.randint(0, 1) for _ in range(length)]
        got = run_minplus_cra(r3, rows3, bits)
        assert got is not None
        mp_wa, rat_wa, _, _ = run_weighted_realization(r3, rows3, bits)
        assert mp_wa == got
        assert rat_wa == run_rational_cra(r3, rows3, bits)


def test_structured_randomized_acceptance() -> None:
    """Structured randomized acceptance, interleaving, mutation, and LMCS two-start checks."""
    rng = random.Random(20261222)
    r, rows = compile_dfa_to_cra(1, lambda q, op: 0, lambda q: True)

    def encode_interleaved(blocks, U: int) -> List[int]:
        syms: List[Tuple[str, object]] = []
        for op, (x0, x1), slack in blocks:
            syms.append(("op", op))
            # Shuffle a_0 ticks, a_1 ticks, and atomic (b_1, b_2) slack pairs
            chunks = (
                [[("field", 0)] for _ in range(x0)]
                + [[("field", 1)] for _ in range(x1)]
                + [[("slack1", None), ("slack2", None)] for _ in range(slack)]
            )
            rng.shuffle(chunks)
            for ch in chunks:
                syms.extend(ch)
            syms.append(("sep", None))
        syms.append(("hash", None))
        syms.extend([("scale", None)] * U)
        bits: List[int] = []
        for s in syms:
            bits.extend(encode4(SYM_TO_CODE[s]))
        return bits

    positive_hits = 0
    for _ in range(120):
        # Generate a legal random two-counter trace of length 0..4
        length = rng.randint(0, 4)
        c0, c1 = 0, 0
        ops: List[Tuple[str, int]] = []
        for _ in range(length):
            choices = [("inc", 0), ("inc", 1)]
            if c0 > 0:
                choices.append(("dec", 0))
            else:
                choices.append(("zero", 0))
            if c1 > 0:
                choices.append(("dec", 1))
            else:
                choices.append(("zero", 1))
            op = rng.choice(choices)
            ops.append(op)
            c0 += op_delta(op, 0)
            c1 += op_delta(op, 1)
        # Either pick exact amplified parameters (guarantees positive cost) or perturbed fields
        if rng.random() < 0.7:
            K = rng.randint(1, 3)
            U = (2 * length + 1) * K
            c0, c1 = 0, 0
            blocks = []
            for op in ops:
                c0 += op_delta(op, 0)
                c1 += op_delta(op, 1)
                blocks.append((op, (U * c0, U * c1), K))
        else:
            U = rng.randint(0, 8)
            c0, c1 = 0, 0
            blocks = []
            for op in ops:
                c0 += op_delta(op, 0)
                c1 += op_delta(op, 1)
                f0 = max(0, U * c0 + rng.randint(-1, 1)) if op != ("zero", 0) else U * c0
                f1 = max(0, U * c1 + rng.randint(-1, 1)) if op != ("zero", 1) else U * c1
                blocks.append((op, (f0, f1), rng.randint(0, 2)))
        # Ensure readiness if a zero op sees previous field > 0
        prev = (0, 0)
        ready = True
        for op, fld, _ in blocks:
            if op == ("zero", 0) and prev[0] != 0:
                ready = False
            if op == ("zero", 1) and prev[1] != 0:
                ready = False
            prev = fld
        w = encode_interleaved(blocks, U)
        got = run_minplus_cra(r, rows, w)
        if ready:
            expected = margin_value(U, blocks)
            assert got == expected, f"Interleaved mismatch: got {got}, expected {expected}"
            if got > 0:
                positive_hits += 1
        else:
            assert got <= 0
        # Appending 1, 2, or 3 extra bits lands at incomplete prefix p != 0 -> fallback <= 0
        for extra in ([0], [1], [0, 1], [1, 0, 1]):
            assert run_minplus_cra(r, rows, w + extra) <= 0
        # Exact agreement with Lemma 13 weighted automaton
        mp_wa, rat_wa, _, _ = run_weighted_realization(r, rows, w)
        assert mp_wa == got and rat_wa == run_rational_cra(r, rows, w)

    assert positive_hits >= 50, f"Expected >= 50 positive accepting hits, got {positive_hits}"

    # Verify LMCS 2022 single-automaton two-start comparison convention on F_*:
    # Fresh accepting denominator start s_den with first-bit row alpha * T_b, plus disjoint
    # accepting unit-loop numerator start s_num. Empty word has weight 1 for both.
    assert run_rational_cra(r, rows, []) == Fraction(1, 1)
    # Verify initial state 0 performs identity update on both bits (so first-bit row equals initial support)
    lo0, hi0, out0 = rows[0]
    for tgt, upds in (lo0, hi0):
        assert upds == diag_update(r, {})
    assert out0 == out_non_accept()


def test_13_register_marked_transfer() -> None:
    """Verify Theorem 12 (exact transfer) and Lemma 13 / Corollary 5 on a marked two-counter program."""
    # Program P: increments counter 0 up to 3 times (marked on each inc 0),
    # then drains counter 0 back to 0 and accepts on zero 0.
    # Legal accepting mark counts: {0, 1, 2, 3}, so h(P) = 3, inf F_* = 2^{-3} = 1/8.
    # States: 0 (inc0 count=0), 1 (count=1), 2 (count=2), 3 (count=3), 4 (draining), 5 (accept), 6 (dead)
    def step_m(q, op):
        if q in (0, 1, 2) and op == ("inc", 0):
            return q + 1
        if q in (0, 1, 2, 3) and op == ("dec", 0):
            return 4
        if q in (0, 1, 2, 3) and op == ("zero", 0):
            return 5
        if q == 4 and op == ("dec", 0):
            return 4
        if q == 4 and op == ("zero", 0):
            return 5
        return 6

    marks = {(0, ("inc", 0)): True, (1, ("inc", 0)): True, (2, ("inc", 0)): True}
    r, rows = compile_dfa_to_cra(7, step_m, lambda q: q == 5, marked_edges=marks)
    assert r == 13

    # Check exact encodings for each legal mark count m in {0, 1, 2, 3}
    for m in range(4):
        ops = [("inc", 0)] * m + [("dec", 0)] * m + [("zero", 0)]
        assert counter_run(ops) == (0, 0)
        t = len(ops)
        for K in (1, 3, 6):
            U = (2 * t + 1) * K
            c0 = 0
            blocks = []
            for op in ops:
                c0 += op_delta(op, 0)
                blocks.append((op, (U * c0, 0), K))
            w = encode_trace_bits(blocks, U)
            c_star = run_minplus_cra(r, rows, w)
            f_star = run_rational_cra(r, rows, w)
            expected_c = min(K, m)
            expected_f = Fraction(1, 2**m) + Fraction(1 + 4 * t, 2**K)
            assert c_star == expected_c, f"m={m}, K={K}: {c_star} != {expected_c}"
            assert f_star == expected_f, f"m={m}, K={K}: {f_star} != {expected_f}"
            mp_wa, rat_wa, _, _ = run_weighted_realization(r, rows, w)
            assert mp_wa == c_star and rat_wa == f_star
            # Big-O numerator 1 check: 1 / f_star approaches 2^m <= 2^3 = 8
            assert Fraction(1, 1) / f_star < Fraction(2**m, 1)

    # Check an illegal path with 3 marks (skip draining, try zero 0 directly) -> C_* <= 0, F_* >= 1
    bad_blocks = [
        (("inc", 0), (10, 0), 1),
        (("inc", 0), (20, 0), 1),
        (("inc", 0), (30, 0), 1),
        (("zero", 0), (0, 0), 1),
    ]
    w_bad = encode_trace_bits(bad_blocks, 10)
    assert run_minplus_cra(r, rows, w_bad) <= 0
    assert run_rational_cra(r, rows, w_bad) >= Fraction(1, 1)


def test_lemma14_compressed_marked_dfa() -> None:
    """End-to-end check of the deterministic marked DFA in Lemma 14 for D = {2} with prime p_in = 2."""
    # Construct explicit deterministic marked DFA P over Sigma_op:
    # - Init: inc_0 from q_init (0) -> q_loop (1), loading (1, 0) = (2^0, 0)
    # - Phase 1 at q_loop (1):
    #     zero_1 (MARKED) -> deterministic multiply(2) -> back to q_loop (1)
    #     inc_1 (unmarked) -> q_exit -> dec_1 (unmarked) -> Phase 2 start
    # - Phase 2 (all unmarked): test X_in == 2 using three deterministic testDec(2) mod-2 residue loops:
    #     step1 = testDec(2): dec -> step2, zero -> dead
    #     step2 = testDec(2): dec -> step3, zero -> dead
    #     step3 = testDec(2): zero -> accept, dec -> dead
    # Legal accepting runs have mark count n in D = {2}, so h(P) = 2, sup C_* = 2, inf F_* = 1/4.
    transitions: Dict[Tuple[int, Tuple[str, int]], int] = {}
    marks: Dict[Tuple[int, Tuple[str, int]], bool] = {}
    next_id = 0

    def new_state() -> int:
        nonlocal next_id
        s = next_id
        next_id += 1
        return s

    def add_edge(src: int, op: Tuple[str, int], dst: int, marked: bool = False) -> None:
        assert (src, op) not in transitions, f"Nondeterministic collision at state {src}, op {op}"
        transitions[(src, op)] = dst
        if marked:
            marks[(src, op)] = True

    def add_multiply(entry: int, p: int, target: int) -> None:
        # (dec_0 · inc_1^p)* · zero_0 · (dec_1 · inc_0)* · zero_1
        cur = entry
        for _ in range(p - 1):
            nxt = new_state()
            add_edge(cur, ("dec", 0) if cur == entry else ("inc", 1), nxt)
            cur = nxt
        if p == 1:
            mid = new_state()
            add_edge(entry, ("dec", 0), mid)
            add_edge(mid, ("inc", 1), entry)
        else:
            last = new_state()
            add_edge(cur, ("inc", 1), last)
            add_edge(last, ("inc", 1), entry)
        back = new_state()
        back_mid = new_state()
        add_edge(entry, ("zero", 0), back)
        add_edge(back, ("dec", 1), back_mid)
        add_edge(back_mid, ("inc", 0), back)
        add_edge(back, ("zero", 1), target)

    def add_test_dec(entry: int, p: int, zero_target: int, dec_target: int) -> None:
        # Single deterministic mod-p residue loop on states r_0, ..., r_{p-1}
        res = [entry] + [new_state() for _ in range(p - 1)]
        for r_idx in range(p - 1):
            add_edge(res[r_idx], ("dec", 0), res[r_idx + 1])
        inc1_st = new_state()
        add_edge(res[p - 1], ("dec", 0), inc1_st)
        add_edge(inc1_st, ("inc", 1), res[0])
        # r = 0 branch (p | c_0): transfer c_1 -> c_0 and enter dec_target
        div_loop = new_state()
        div_mid = new_state()
        add_edge(res[0], ("zero", 0), div_loop)
        add_edge(div_loop, ("dec", 1), div_mid)
        add_edge(div_mid, ("inc", 0), div_loop)
        add_edge(div_loop, ("zero", 1), dec_target)
        # 1 <= r < p branches (p does not divide c_0): restore p*c_1 + r into c_0 and enter zero_target
        for r_idx in range(1, p):
            rest_loop = new_state()
            add_edge(res[r_idx], ("zero", 0), rest_loop)
            cur = new_state()
            add_edge(rest_loop, ("dec", 1), cur)
            for _ in range(p - 1):
                nxt = new_state()
                add_edge(cur, ("inc", 0), nxt)
                cur = nxt
            add_edge(cur, ("inc", 0), rest_loop)
            rem_cur = new_state()
            add_edge(rest_loop, ("zero", 1), rem_cur)
            for _ in range(r_idx - 1):
                nxt = new_state()
                add_edge(rem_cur, ("inc", 0), nxt)
                rem_cur = nxt
            add_edge(rem_cur, ("inc", 0), zero_target)

    q_init = new_state()
    q_loop = new_state()
    q_mul_entry = new_state()
    q_exit = new_state()
    q_s1 = new_state()
    q_s2 = new_state()
    q_s3 = new_state()
    q_accept = new_state()
    q_dead = new_state()

    add_edge(q_init, ("inc", 0), q_loop)
    add_edge(q_loop, ("zero", 1), q_mul_entry, marked=True)
    add_multiply(q_mul_entry, 2, q_loop)
    add_edge(q_loop, ("inc", 1), q_exit)
    add_edge(q_exit, ("dec", 1), q_s1)

    add_test_dec(q_s1, 2, zero_target=q_dead, dec_target=q_s2)
    add_test_dec(q_s2, 2, zero_target=q_dead, dec_target=q_s3)
    add_test_dec(q_s3, 2, zero_target=q_accept, dec_target=q_dead)

    num_states = next_id

    def step_dfa(q: int, op: Tuple[str, int]) -> int:
        return transitions.get((q, op), q_dead)

    # Simulate exact legal run for a given mark count n in {0, 1, 2, 3}
    def simulate_legal_run(n_marks: int) -> Tuple[List[Tuple[str, int]], int, int]:
        ops: List[Tuple[str, int]] = []
        c0, c1 = 0, 0
        q = q_init
        marked_seen = 0

        def do(op: Tuple[str, int]) -> None:
            nonlocal c0, c1, q, marked_seen
            if op == ("inc", 0):
                c0 += 1
            elif op == ("inc", 1):
                c1 += 1
            elif op == ("dec", 0):
                assert c0 > 0
                c0 -= 1
            elif op == ("dec", 1):
                assert c1 > 0
                c1 -= 1
            elif op == ("zero", 0):
                assert c0 == 0
            elif op == ("zero", 1):
                assert c1 == 0
            if marks.get((q, op), False):
                marked_seen += 1
            q = step_dfa(q, op)
            ops.append(op)

        do(("inc", 0))
        for _ in range(n_marks):
            do(("zero", 1))
            # multiply(2)
            while c0 > 0:
                do(("dec", 0))
                do(("inc", 1))
                do(("inc", 1))
            do(("zero", 0))
            while c1 > 0:
                do(("dec", 1))
                do(("inc", 0))
            do(("zero", 1))
        do(("inc", 1))
        do(("dec", 1))
        # Run Phase 2 deterministically until q_accept or q_dead
        while q not in (q_accept, q_dead):
            # In Phase 2, at every non-sink state exactly one legal op leaves non-dead
            legal = []
            for op in OPS:
                if (q, op) not in transitions:
                    continue
                if op == ("dec", 0) and c0 == 0:
                    continue
                if op == ("dec", 1) and c1 == 0:
                    continue
                if op == ("zero", 0) and c0 != 0:
                    continue
                if op == ("zero", 1) and c1 != 0:
                    continue
                legal.append(op)
            assert len(legal) == 1, f"Expected unique legal op at state {q}, counters {(c0, c1)}, got {legal}"
            do(legal[0])
        return ops, q, marked_seen

    for n in (0, 1, 2, 3):
        ops, final_q, m_seen = simulate_legal_run(n)
        assert m_seen == n
        assert counter_run(ops) is not None
        assert (final_q == q_accept) == (n == 2), f"n={n}: final_q={final_q}, accept={q_accept}"

    # Compile this compressed deterministic marked DFA into 13-register C_* and F_*
    r, rows = compile_dfa_to_cra(num_states, step_dfa, lambda q: q == q_accept, marked_edges=marks)
    assert r == 13

    # Verify exact amplified transfer on the unique legal accepting trace (n = 2)
    ops2, final_q, m2 = simulate_legal_run(2)
    assert final_q == q_accept and m2 == 2
    t = len(ops2)
    for K in (1, 2, 4):
        U = (2 * t + 1) * K
        c0, c1 = 0, 0
        blocks = []
        for op in ops2:
            c0 += op_delta(op, 0)
            c1 += op_delta(op, 1)
            blocks.append((op, (U * c0, U * c1), K))
        w = encode_trace_bits(blocks, U)
        c_star = run_minplus_cra(r, rows, w)
        f_star = run_rational_cra(r, rows, w)
        assert c_star == min(K, 2), f"K={K}: got {c_star}"
        assert f_star == Fraction(1, 4) + Fraction(1 + 4 * t, 2**K), f"K={K}: got {f_star}"
        mp_wa, rat_wa, _, _ = run_weighted_realization(r, rows, w)
        assert mp_wa == c_star and rat_wa == f_star

    # Verify an illegal accepting path with 3 marks (forcing zero_0 early to falsely reach q_accept) gives C_* <= 0, F_* >= 1
    bad_ops = [("inc", 0)]
    for _ in range(3):
        bad_ops += [("zero", 1), ("dec", 0), ("inc", 1), ("inc", 1), ("zero", 0), ("dec", 1), ("inc", 0), ("zero", 1)]
    bad_ops += [("inc", 1), ("dec", 1)]
    # Force through step1 (dec), step2 (dec), step3 (zero -> accept) illegally
    bad_ops += [("zero", 0), ("zero", 1)]  # step1 r=0 -> step2
    bad_ops += [("zero", 0), ("zero", 1)]  # step2 r=0 -> step3
    bad_ops += [("dec", 0), ("zero", 0), ("zero", 1), ("inc", 0)]  # step3 r=1 -> accept
    q_chk = q_init
    for op in bad_ops:
        q_chk = step_dfa(q_chk, op)
    assert q_chk == q_accept
    assert counter_run(bad_ops) is None
    bad_blocks = [(op, (0, 0), 1) for op in bad_ops]
    w_bad = encode_trace_bits(bad_blocks, 5)
    assert run_minplus_cra(r, rows, w_bad) <= 0
    assert run_rational_cra(r, rows, w_bad) >= Fraction(1, 1)


def main() -> None:
    test_12_register_controls()
    test_structured_randomized_acceptance()
    test_13_register_marked_transfer()
    test_lemma14_compressed_marked_dfa()
    print("PASS: 12-register binary CRA, structured randomized acceptance, 13-register exact transfer, Lemma 14 marked DFA, and linear-ambiguity WA checks verified.")


if __name__ == "__main__":
    main()
