#!/usr/bin/env python3
"""Exact stdlib verifier for an independent Python reference priority-circuit compiler.

Note on scope: this script implements an independent Python reference compiler
for the same counter-pair and priority-circuit architecture rather than
exporting Lean's `QueueCircuit.compileNetwork`. It uses a fixed tick grid
(T = 10^10, EPS = 10 ticks = 10^-9, gate spacing 5*EPS) and explicit fan-out
buffer stations (different from Lean's `a_g = 0.02 + 10*g*eps`, `eps = 10/K`,
and `28*R + 6*G` station count). Lean's `compileNetwork` itself is formally
verified in `candidate/formal/CircuitNetwork.lean` through `Solution.lean`.

Compiles finite controllers into pure deterministic multiclass static-priority
queueing networks (positive rational service times, infinite buffers, acyclic
class-to-class routes, period-18 exogenous streams, nominal load <= 89/100 at
every station) and simulates from the empty state with zero Python control
logic under both simultaneous-event rules (arrivals-first and old-waiters-first).

Checks:
1. Detector simultaneous-arrival tie control (transit rank 0 beats probe rank 1).
2. Compiled single-counter program under both event rules + corrupt-transit control.
3. Compiled 2-register (R0, R1) 3-start zero-test protocol executing INC, DEC
   (nonzero and zero branches), cross-register switching, unrelated-pair holds,
   and HALT under both event rules, verifying exact register run lengths and
   post-halt periodicity.
4. Compiled 3-register unary counter transfer loop with backward branches and
   both transfer directions (2,0,0) -> (0,2,0) -> (2,0,0) reaching HALT at
   frame 110 under both event rules (unary counter loops, not a base-b TM).
"""

from collections import Counter, defaultdict, deque
from heapq import heappop, heappush
from itertools import count

# One time unit = 10^10 ticks; e = 10^8 ticks (0.01); epsilon = 10 ticks (10^-9).
T = 10_000_000_000
EPS = 10
E = T // 100
FRAME = 9 * T
PERIOD = 18 * T
HALF = T // 2
D = EPS // 10


class Station:
    def __init__(self, name):
        self.name = name
        self.waiting = []
        self.active = None
        self.load = 0


class Origin:
    def __init__(self, early, label):
        self.early = early
        self.label = label
        self.edge = None


class Input:
    def __init__(self, early, station, duration, rank, label):
        self.early = early
        self.station = station
        self.duration = duration
        self.rank = rank
        self.label = label
        self.after = Origin(early + duration, label + ":after")


class BaseCompiler:
    """Generic multi-register fixed-route priority queue network compiler."""

    def __init__(self, n_regs, n_mem):
        self.n_regs = n_regs
        self.n_mem = n_mem
        self.stations = []
        self.sources = []
        self.inputs = []
        self.gates = [0, 0]
        self.detectors = [
            [self.station(f"detector {r}:{side}") for side in range(2)]
            for r in range(n_regs)
        ]
        self.main = [
            [self.station(f"main {r}:{side}") for side in range(2)]
            for r in range(n_regs)
        ]
        self.memory = [
            [Origin(p * FRAME + 2 * T // 100, f"memory {p}:{i}") for i in range(n_mem)]
            for p in range(2)
        ]
        self.reports = [
            [[None, None] for _ in range(n_regs)]
            for _ in range(2)
        ]
        for parity in range(2):
            for r in range(n_regs):
                for side in range(2):
                    name = f"detector probe {parity}:{r}:{side}"
                    o = Origin(parity * FRAME + E + 11 * D, name)
                    self.reports[parity][r][side] = o
                    # Transit has rank 0; detector probe has rank 1 (lower priority).
                    self.source(
                        name,
                        parity * FRAME + E + EPS,
                        self.detectors[r][side],
                        D,
                        1,
                        o,
                        ("detector", parity, r, side),
                    )

    def station(self, name):
        s = Station(name)
        self.stations.append(s)
        return s

    def source(self, name, phase, station, duration, rank, origin, tag=None):
        assert 0 <= phase < PERIOD and duration > 0
        self.sources.append((name, phase, station, duration, rank, origin, tag))
        station.load += duration

    def connect(self, origin, target):
        assert origin.edge is None, origin.label
        origin.edge = target

    def gate(self, parity, inputs, unary=False):
        self.gates[parity] += 1
        i = self.gates[parity]
        a = parity * FRAME + 2 * T // 100 + 5 * i * EPS
        s = self.station(f"gate {parity}:{i}")
        after = []
        for j, origin in enumerate(inputs):
            inp = Input(a, s, 15 * D, j + 1, f"gate {parity}:{i} input {j}")
            self.inputs.append(inp)
            self.connect(origin, inp)
            after.append(inp.after)
            s.load += inp.duration
        output = Origin(a + 6 * D, f"gate {parity}:{i} probe")
        self.source(output.label, a + 5 * D, s, D, 0, output)
        assert not unary or len(inputs) == 1
        return output, after

    def copy(self, parity, wire):
        inverted, continuation = self.gate(parity, [wire[0]], unary=True)
        wire[0] = continuation[0]
        restored, _ = self.gate(parity, [inverted], unary=True)
        return [restored]

    def nor(self, parity, *wires):
        origins = [self.copy(parity, w)[0] for w in wires]
        out, _ = self.gate(parity, origins)
        return [out]

    def neg(self, parity, w):
        return self.nor(parity, w)

    def both(self, parity, a, b):
        return self.nor(parity, self.neg(parity, a), self.neg(parity, b))

    def either(self, parity, a, b):
        return self.neg(parity, self.nor(parity, a, b))

    def const_one(self, parity):
        one, _ = self.gate(parity, [])
        return [one]

    def release(self, parity, reg, side, kind, indicators):
        offsets = (6 * T, 7 * T, 8 * T, 9 * T + HALF) if kind == "P" else (HALF, 9 * T + HALF)
        s = self.station(f"release {parity}:{reg}:{side}:{kind}")
        r0 = offsets[0]
        a = parity * FRAME + r0 - D - EPS // 2
        for i, (offset, wire) in enumerate(zip(offsets[1:], indicators)):
            inp = Input(
                a,
                s,
                offset - r0 + EPS // 2,
                i + 1,
                f"indicator {parity}:{reg}:{side}:{kind}:{offset // HALF}",
            )
            self.inputs.append(inp)
            self.connect(self.copy(parity, wire)[0], inp)
            s.load += inp.duration
        self.source(
            f"release probe {parity}:{reg}:{side}:{kind}",
            parity * FRAME + r0 - D,
            s,
            D,
            0,
            None,
            ("release", parity, reg, side, kind),
        )

    def build_circuit(self, parity):
        raise NotImplementedError

    def compile(self):
        outputs = [self.build_circuit(p) for p in range(2)]
        self.memory_inputs = {}
        for p in range(2):
            for i, out in enumerate(outputs[p]):
                root = self.memory[1 - p][i]
                assert root.edge is not None, f"unused memory bit {1 - p}:{i}"
                self.memory_inputs[root.edge.label] = (1 - p, i, root.edge.early)
                self.connect(out, root.edge)
        assert max((5 * g + 10) * EPS for g in self.gates) < T // 100

        origins = [src[5] for src in self.sources if src[5] is not None]
        origins += [inp.after for inp in self.inputs]
        origins += [o for par in self.reports for reg in par for o in reg]
        seen = set()
        for origin in origins:
            if id(origin) in seen or origin.edge is None:
                continue
            seen.add(id(origin))
            target = origin.edge
            delay = (target.early - origin.early) % PERIOD
            assert 0 < delay < 10 * T, (origin.label, target.label, delay)
            s = self.station("delay " + origin.label)
            s.load = delay
            origin.edge = (s, delay, target)

        # Verify acyclic deterministic class-to-class route graph.
        edges = set()
        for origin in origins:
            if origin.edge is not None:
                delay_st, _, target = origin.edge
                edges.add((origin.label, delay_st.name))
                edges.add((delay_st.name, target.after.label))
        for name, _, _, _, _, _, tag in self.sources:
            if tag and tag[0] == "release":
                edges.add((name, f"main {tag[2]}:{tag[3]}:{tag[4]}"))
        for r in range(self.n_regs):
            for side in range(2):
                edges.add((f"data L {r}:{side}", f"data transit {r}:{side}"))
                edges.add((f"data transit {r}:{side}", f"main {r}:{1 - side}:H"))
        graph = defaultdict(set)
        degree = Counter()
        vertices = set()
        for u, v in edges:
            graph[u].add(v)
            degree[v] += 1
            vertices.update((u, v))
        ready = deque(v for v in vertices if degree[v] == 0)
        visited = 0
        while ready:
            u = ready.popleft()
            visited += 1
            for v in graph[u]:
                degree[v] -= 1
                if degree[v] == 0:
                    ready.append(v)
        assert visited == len(vertices), "cyclic class routes"

        # Verify exact nominal load <= 89/100 at every station.
        for r in range(self.n_regs):
            for side in range(2):
                self.main[r][side].load = 2 * (5 * T + 2 * T + T + E)
                self.detectors[r][side].load += 4 * EPS
        for s in self.stations:
            assert 100 * s.load <= 89 * PERIOD, (s.name, s.load / PERIOD)
        return self


class SingleCounterCompiler(BaseCompiler):
    """Single-counter fixed-sequence test controller."""

    def __init__(self):
        super().__init__(n_regs=1, n_mem=9)

    def build_circuit(self, parity):
        mode, ready, *stages = [[o] for o in self.memory[parity]]
        no_a, no_b = [[o] for o in self.reports[parity][0]]
        report_a, report_b = self.neg(parity, no_a), self.neg(parity, no_b)
        selected = self.either(
            parity,
            self.both(parity, mode, report_a),
            self.both(parity, self.neg(parity, mode), report_b),
        )
        switch = self.both(parity, ready, selected)
        new_mode = self.either(
            parity,
            self.both(parity, mode, self.neg(parity, switch)),
            self.both(parity, self.neg(parity, mode), switch),
        )
        any_stage = stages[0]
        for w in stages[1:]:
            any_stage = self.either(parity, any_stage, w)
        zero = self.neg(parity, any_stage)
        new_stages = []
        for i, old in enumerate(stages):
            stay = self.both(parity, old, self.neg(parity, switch))
            incoming = self.both(parity, zero if i == 0 else stages[i - 1], switch)
            val = self.either(parity, stay, incoming)
            if i == 6:
                val = self.either(parity, val, old)
            new_stages.append(val)
        new_any = new_stages[0]
        for w in new_stages[1:]:
            new_any = self.either(parity, new_any, w)
        q1 = self.either(
            parity,
            self.neg(parity, new_any),
            self.either(parity, new_stages[1], new_stages[2]),
        )
        q3 = self.either(parity, new_stages[4], new_stages[5])
        q2 = self.neg(parity, self.either(parity, q1, q3))
        for side in range(2):
            sending = self.neg(parity, new_mode) if side == 0 else new_mode
            receiving = self.neg(parity, sending)
            self.release(
                parity,
                0,
                side,
                "P",
                [self.both(parity, sending, q2), self.both(parity, sending, q1), receiving],
            )
            self.release(parity, 0, side, "Q", [sending])
        one = self.const_one(parity)
        values = [new_mode, one] + new_stages
        return [self.copy(parity, w)[0] for w in values]


class TwoRegisterProtocolCompiler(BaseCompiler):
    """Full 2-register 3-start zero-test protocol compiled to pure priority queues.

    Program:
      pc=0: INC R0 -> pc=1
      pc=1: INC R0 -> pc=2
      pc=2: DEC R0 -> if R0>0 then pc=3 else pc=5
      pc=3: DEC R1 -> if R1==0 then pc=4 else pc=5   (exercises 1-frame zero test!)
      pc=4: INC R1 -> pc=5
      pc=5: HALT   (hold both R0 and R1 forever)

    Memory layout (16 bits, all 0 at frame 0):
      0: ready
      1, 2: mode[0], mode[1]
      3, 4: q1[0], q3[0]
      5, 6: q1[1], q3[1]
      7..11: pc[1..5]  (one-hot; pc=0 is NOR(pc[1..5]))
      12, 13: phase[1], phase[2]  (one-hot; phase=0 is NOR(phase[1], phase[2]))
      14: just_started  (1 iff start 1 occurred on the immediately preceding frame)
      15: took_zero     (1 iff the 1-frame zero test fired at start 2)
    """

    def __init__(self):
        super().__init__(n_regs=2, n_mem=16)

    def build_circuit(self, parity):
        m = [[o] for o in self.memory[parity]]
        ready = m[0]
        mode = [m[1], m[2]]
        q1_old = [m[3], m[5]]
        q3_old = [m[4], m[6]]
        pc_hi = m[7:12]  # pc[1..5]
        ph1, ph2 = m[12], m[13]
        just_started = m[14]
        took_zero = m[15]

        # Decode pc[0..5] and phase[0..2].
        any_pc = pc_hi[0]
        for w in pc_hi[1:]:
            any_pc = self.either(parity, any_pc, w)
        pc = [self.neg(parity, any_pc)] + pc_hi
        ph0 = self.nor(parity, ph1, ph2)

        # Read detector reports and compute switch[r] and new_mode[r].
        switch = []
        new_mode = []
        for r in range(2):
            no_a, no_b = [[o] for o in self.reports[parity][r]]
            rep_a, rep_b = self.neg(parity, no_a), self.neg(parity, no_b)
            sel = self.either(
                parity,
                self.both(parity, mode[r], rep_a),
                self.both(parity, self.neg(parity, mode[r]), rep_b),
            )
            sw = self.both(parity, ready, sel)
            switch.append(sw)
            nm = self.either(
                parity,
                self.both(parity, mode[r], self.neg(parity, sw)),
                self.both(parity, self.neg(parity, mode[r]), sw),
            )
            new_mode.append(nm)

        # Addressed register and operation type (active when pc != 5).
        addr_r0 = self.either(parity, pc[0], self.either(parity, pc[1], pc[2]))
        addr_r1 = self.either(parity, pc[3], pc[4])
        is_inc = self.either(parity, pc[0], self.either(parity, pc[1], pc[4]))
        is_dec = self.either(parity, pc[2], pc[3])

        addr_sw = self.either(
            parity,
            self.both(parity, addr_r0, switch[0]),
            self.both(parity, addr_r1, switch[1]),
        )
        start1 = self.both(parity, ph0, addr_sw)
        start2 = self.both(parity, ph1, addr_sw)
        start3 = self.both(parity, ph2, addr_sw)

        # Update protocol phase and 1-frame zero-test flags.
        new_ph1 = self.either(parity, start1, self.both(parity, ph1, self.neg(parity, addr_sw)))
        new_ph2 = self.either(parity, start2, self.both(parity, ph2, self.neg(parity, addr_sw)))
        new_just_started = self.copy(parity, start1)

        zero_at_2 = self.both(parity, start2, just_started)
        new_took_zero = self.either(
            parity,
            zero_at_2,
            self.both(parity, took_zero, self.neg(parity, self.either(parity, start2, start3))),
        )

        # Update pc[1..5] at start3.
        stay_pc = self.neg(parity, start3)
        inc_pc1 = self.both(parity, start3, pc[0])
        inc_pc2 = self.both(parity, start3, pc[1])
        inc_pc3 = self.both(parity, start3, self.both(parity, pc[2], self.neg(parity, took_zero)))
        inc_pc4 = self.both(parity, start3, self.both(parity, pc[3], took_zero))
        err_halt = self.either(
            parity,
            self.both(parity, pc[2], took_zero),
            self.both(parity, pc[3], self.neg(parity, took_zero)),
        )
        inc_pc5 = self.both(parity, start3, self.either(parity, pc[4], err_halt))

        new_pc_hi = [
            self.either(parity, self.both(parity, pc[1], stay_pc), inc_pc1),
            self.either(parity, self.both(parity, pc[2], stay_pc), inc_pc2),
            self.either(parity, self.both(parity, pc[3], stay_pc), inc_pc3),
            self.either(parity, self.both(parity, pc[4], stay_pc), inc_pc4),
            self.either(parity, pc[5], inc_pc5),
        ]

        # Update q[r] = (q1[r], q3[r]):
        # - In setup frame (ready == 0): q = 1 (q1=1, q3=0).
        # - If switch[r] == 0: keep old q[r] (constant throughout the run).
        # - If switch[r] == 1: choose q=1 at start2 of INC, q=3 at start2 of DEC with v>0, else HOLD (q=2).
        setup_frame = self.neg(parity, ready)
        new_q1 = []
        new_q3 = []
        for r, is_addr_r in ((0, addr_r0), (1, addr_r1)):
            s2_r = self.both(parity, start2, is_addr_r)
            choose_q1 = self.both(parity, s2_r, is_inc)
            choose_q3 = self.both(parity, s2_r, self.both(parity, is_dec, self.neg(parity, just_started)))
            keep_r = self.both(parity, ready, self.neg(parity, switch[r]))
            nq1 = self.either(parity, setup_frame, self.either(parity, self.both(parity, keep_r, q1_old[r]), choose_q1))
            nq3 = self.either(parity, self.both(parity, keep_r, q3_old[r]), choose_q3)
            nq2 = self.nor(parity, nq1, nq3)
            new_q1.append(nq1)
            new_q3.append(nq3)
            for side in range(2):
                sending = self.neg(parity, new_mode[r]) if side == 0 else new_mode[r]
                receiving = self.neg(parity, sending)
                self.release(
                    parity,
                    r,
                    side,
                    "P",
                    [self.both(parity, sending, nq2), self.both(parity, sending, nq1), receiving],
                )
                self.release(parity, r, side, "Q", [sending])

        one = self.const_one(parity)
        values = (
            [one, new_mode[0], new_mode[1], new_q1[0], new_q3[0], new_q1[1], new_q3[1]]
            + new_pc_hi
            + [new_ph1, new_ph2, new_just_started, new_took_zero]
        )
        return [self.copy(parity, w)[0] for w in values]


class FinProgCompiler(BaseCompiler):
    """Generic multi-register 3-start compiler matching Lean's QueueController.frame.

    Each instruction in `code` is one of:
      ("INC", addr, next_pc)
      ("DEC", addr, next_pos, next_zero)
      ("HALT",)
    Supports arbitrary backward jumps (loops) and multi-register transfers.
    """

    def __init__(self, n_regs, code):
        self.code = code
        n_pc = len(code)
        # Memory layout (all 0 in frame 0):
        #   0: ready
        #   1..n_regs: mode[r]
        #   1+n_regs..1+3*n_regs-1: q1[r], q3[r]
        #   1+3*n_regs..3*n_regs+n_pc-1: pc[1..n_pc-1] (one-hot; pc[0] = NOR(pc[1..n_pc-1]))
        #   then: ph1, ph2, just_started, took_zero
        self.pc_offset = 1 + 3 * n_regs
        self.ph1_idx = self.pc_offset + (n_pc - 1)
        n_mem = self.ph1_idx + 4
        super().__init__(n_regs=n_regs, n_mem=n_mem)

    def or_list(self, parity, wires):
        if not wires:
            return self.neg(parity, self.const_one(parity))
        acc = wires[0]
        for w in wires[1:]:
            acc = self.either(parity, acc, w)
        return acc

    def build_circuit(self, parity):
        m = [[o] for o in self.memory[parity]]
        ready = m[0]
        mode = [m[1 + r] for r in range(self.n_regs)]
        q1_old = [m[1 + self.n_regs + 2 * r] for r in range(self.n_regs)]
        q3_old = [m[1 + self.n_regs + 2 * r + 1] for r in range(self.n_regs)]
        pc_hi = m[self.pc_offset:self.ph1_idx]
        ph1, ph2, just_started, took_zero = m[self.ph1_idx:self.ph1_idx + 4]

        pc = [self.neg(parity, self.or_list(parity, pc_hi))] + pc_hi
        ph0 = self.nor(parity, ph1, ph2)

        switch = []
        new_mode = []
        for r in range(self.n_regs):
            no_a, no_b = [[o] for o in self.reports[parity][r]]
            rep_a, rep_b = self.neg(parity, no_a), self.neg(parity, no_b)
            sel = self.either(
                parity,
                self.both(parity, mode[r], rep_a),
                self.both(parity, self.neg(parity, mode[r]), rep_b),
            )
            sw = self.both(parity, ready, sel)
            switch.append(sw)
            nm = self.either(
                parity,
                self.both(parity, mode[r], self.neg(parity, sw)),
                self.both(parity, self.neg(parity, mode[r]), sw),
            )
            new_mode.append(nm)

        addr_w = [
            self.or_list(
                parity,
                [pc[l] for l, ins in enumerate(self.code) if ins[0] in ("INC", "DEC") and ins[1] == r],
            )
            for r in range(self.n_regs)
        ]
        is_inc = self.or_list(parity, [pc[l] for l, ins in enumerate(self.code) if ins[0] == "INC"])
        is_dec = self.or_list(parity, [pc[l] for l, ins in enumerate(self.code) if ins[0] == "DEC"])

        addr_sw = self.or_list(parity, [self.both(parity, addr_w[r], switch[r]) for r in range(self.n_regs)])
        start1 = self.both(parity, ph0, addr_sw)
        start2 = self.both(parity, ph1, addr_sw)
        start3 = self.both(parity, ph2, addr_sw)

        not_addr_sw = self.neg(parity, addr_sw)
        new_ph1 = self.either(parity, start1, self.both(parity, ph1, not_addr_sw))
        new_ph2 = self.either(parity, start2, self.both(parity, ph2, not_addr_sw))
        new_just_started = self.copy(parity, start1)

        zero_at_2 = self.both(parity, start2, just_started)
        new_took_zero = self.either(
            parity,
            zero_at_2,
            self.both(parity, took_zero, self.neg(parity, self.either(parity, start2, start3))),
        )

        stay_pc = self.neg(parity, start3)
        not_tz = self.neg(parity, took_zero)
        new_pc_hi = []
        for k in range(1, len(self.code)):
            incoming = []
            for l, ins in enumerate(self.code):
                if ins[0] == "INC" and ins[2] == k:
                    incoming.append(pc[l])
                elif ins[0] == "DEC":
                    if ins[2] == k and ins[3] == k:
                        incoming.append(pc[l])
                    elif ins[2] == k:
                        incoming.append(self.both(parity, pc[l], not_tz))
                    elif ins[3] == k:
                        incoming.append(self.both(parity, pc[l], took_zero))
            jump_k = self.both(parity, start3, self.or_list(parity, incoming))
            new_pc_hi.append(self.either(parity, self.both(parity, pc[k], stay_pc), jump_k))

        setup_frame = self.neg(parity, ready)
        not_just = self.neg(parity, just_started)
        dec_pos = self.both(parity, is_dec, not_just)
        new_q1, new_q3 = [], []
        for r in range(self.n_regs):
            s2_r = self.both(parity, start2, addr_w[r])
            choose_q1 = self.both(parity, s2_r, is_inc)
            choose_q3 = self.both(parity, s2_r, dec_pos)
            keep_r = self.both(parity, ready, self.neg(parity, switch[r]))
            nq1 = self.either(parity, setup_frame, self.either(parity, self.both(parity, keep_r, q1_old[r]), choose_q1))
            nq3 = self.either(parity, self.both(parity, keep_r, q3_old[r]), choose_q3)
            nq2 = self.nor(parity, nq1, nq3)
            new_q1.append(nq1)
            new_q3.append(nq3)
            for side in range(2):
                sending = self.neg(parity, new_mode[r]) if side == 0 else new_mode[r]
                receiving = self.neg(parity, sending)
                self.release(
                    parity,
                    r,
                    side,
                    "P",
                    [self.both(parity, sending, nq2), self.both(parity, sending, nq1), receiving],
                )
                self.release(parity, r, side, "Q", [sending])

        one = self.const_one(parity)
        q_interleaved = []
        for r in range(self.n_regs):
            q_interleaved.extend([new_q1[r], new_q3[r]])
        values = [one] + new_mode + q_interleaved + new_pc_hi + [new_ph1, new_ph2, new_just_started, new_took_zero]
        return [self.copy(parity, w)[0] for w in values]


def simulate(compiled, old_waiters_first, frames, corrupt=False):
    """Pure priority-queue discrete-event simulator with zero Python control logic."""
    c = compiled
    events = []
    serial = count()
    queue_serial = count()
    end = frames * FRAME
    arrivals = Counter()
    expected = Counter()
    releases = {}
    reports = {}
    starts = defaultdict(list)
    memory_arrivals = {}

    def event(t, kind, data):
        if t <= end:
            heappush(events, (t, next(serial), kind, data))

    def schedule(t, station, duration, rank, origin, tag):
        event(t, "arrival", (station, duration, rank, origin, tag))

    for name, phase, station, duration, rank, origin, tag in c.sources:
        for t in range(phase, end, PERIOD):
            expected[name] += 1
            schedule(t, station, duration, rank, origin, ("source", name, tag))
    for r in range(c.n_regs):
        for side in range(2):
            for parity in range(2):
                name = f"L {r}:{side}:{parity}"
                for t in range(parity * FRAME, end, PERIOD):
                    expected[name] += 1
                    schedule(t, c.main[r][side], E, 3, None, ("L", name, r, side))

    def dispatch(t):
        for station in c.stations:
            if station.active is None and station.waiting:
                _, _, job = heappop(station.waiting)
                station.active = job
                duration, rank, origin, tag = job
                if tag[0] == "L":
                    starts["L", tag[2], tag[3]].append(t)
                elif tag[0] == "main":
                    starts["main", tag[1], tag[2], tag[3]].append(t)
                event(t + duration, "finish", station)

    while events:
        t = events[0][0]
        batch = []
        while events and events[0][0] == t:
            batch.append(heappop(events))
        incoming = []
        for _, _, typ, data in batch:
            if typ == "arrival":
                incoming.append(data)
                continue
            station = data
            duration, rank, origin, tag = station.active
            station.active = None
            if tag[0] == "source" and origin is not None:
                delta = (t - origin.early) % PERIOD
                assert delta in (0, EPS), (tag[1], t, delta)
            if tag[0] == "L":
                _, _, r, side = tag
                transit = EPS // 2 if corrupt and r == 0 and side == 1 else 2 * EPS
                incoming.append((c.detectors[r][side], transit, 0, None, ("transit", r, side)))
            elif tag[0] == "transit":
                _, r, side = tag
                incoming.append((c.main[r][1 - side], T, 2, None, ("main", "H", r, 1 - side)))
            elif tag[0] == "source" and tag[2] is not None:
                info = tag[2]
                if info[0] == "detector":
                    _, parity, r, side = info
                    frame = t // FRAME
                    assert frame % 2 == parity
                    delta = t - frame * FRAME - E
                    assert delta in (11 * D, 21 * D), (frame, r, side, delta)
                    reports[frame, r, side] = delta == 21 * D
                elif info[0] == "release":
                    _, parity, r, side, kind = info
                    frame = (t - (t % PERIOD) + parity * FRAME) // FRAME
                    if t % PERIOD < parity * FRAME:
                        frame -= 2
                    assert (frame, r, side, kind) not in releases
                    releases[frame, r, side, kind] = t - frame * FRAME
                    incoming.append((
                        c.main[r][side],
                        5 * T if kind == "P" else 2 * T,
                        0 if kind == "P" else 1,
                        None,
                        ("main", kind, r, side),
                    ))
            if origin is not None and origin.edge is not None:
                delay_st, delay, target = origin.edge
                incoming.append((delay_st, delay, 0, None, ("delay", target)))
            elif tag[0] == "delay":
                target = tag[1]
                delta = (t - target.early) % PERIOD
                assert delta in (0, EPS), (target.label, t, delta)
                if target.label in c.memory_inputs:
                    parity, index, early = c.memory_inputs[target.label]
                    frame = t // FRAME
                    assert frame % 2 == parity
                    delta = t - (frame // 2) * PERIOD - early
                    assert delta in (0, EPS), (frame, index, delta)
                    assert (frame, index) not in memory_arrivals
                    memory_arrivals[frame, index] = delta == 0
                incoming.append((target.station, target.duration, target.rank, target.after, ("input", target.label)))
        if t == end:
            break
        if old_waiters_first:
            dispatch(t)
        for station, duration, rank, origin, tag in incoming:
            if tag[0] in ("source", "L"):
                arrivals[tag[1]] += 1
            heappush(station.waiting, (rank, next(queue_serial), (duration, rank, origin, tag)))
        dispatch(t)
    assert arrivals == expected, (arrivals - expected, expected - arrivals)
    return releases, reports, starts, memory_arrivals


def check_detector_tie(old_waiters_first):
    """Verify transit (rank 0) precedes a simultaneous detector probe (rank 1)."""
    c = SingleCounterCompiler().compile()
    c.sources = [
        (name, E if tag == ("detector", 0, 0, 0) else phase, st, dur, rank, orig, tag)
        for name, phase, st, dur, rank, orig, tag in c.sources
    ]
    _, reports, _, _ = simulate(c, old_waiters_first, 1)
    assert reports[0, 0, 0], "transit must precede a simultaneous probe"


def check_single_counter(old_waiters_first, frames=17, corrupt=False):
    c = SingleCounterCompiler().compile()
    releases, reports, starts, memory = simulate(c, old_waiters_first, frames, corrupt)
    sender, ready, stage = 0, False, 0
    program = (1, 2, 1, 1, 2, 3, 3, 2)
    boundaries = []
    assert reports[0, 0, 0], "frame 0 detector report missing at (r=0, side=0)"
    assert reports[0, 0, 1], "frame 0 detector report missing at (r=0, side=1)"
    for frame in range(frames - 2):
        prev = [sender, ready] + [stage == i for i in range(1, 8)]
        if frame == 0:
            assert all((frame, i) not in memory for i in range(9))
        else:
            assert [memory[frame, i] for i in range(9)] == prev, frame
        if ready and reports[frame, 0, 1 - sender]:
            sender = 1 - sender
            stage = min(stage + 1, 7)
            boundaries.append(frame)
        ready = True
        q = program[stage]
        for side in range(2):
            sending = side == sender
            assert releases[frame, 0, side, "P"] == ((9 - q) * T if sending else 9 * T + HALF)
            assert releases[frame, 0, side, "Q"] == (9 * T + HALF if sending else HALF)
    assert boundaries == [1, 2, 3, 5, 8, 11, 13, 14], boundaries
    return len(c.stations), sum(c.gates), len(memory), boundaries


def check_two_register_protocol(old_waiters_first, frames=34):
    c = TwoRegisterProtocolCompiler().compile()
    releases, reports, starts, memory = simulate(c, old_waiters_first, frames)

    # Extract actual run starts for R0 and R1 strictly from detector reports (frame >= 1).
    # In frame 0 both sides report (setup). After frame 0, a new run starts at frame f
    # whenever the previous receiver reports at frame f.
    r0_starts = []
    r1_starts = []
    mode = [0, 0]
    for f in range(1, frames - 2):
        for r, lst in ((0, r0_starts), (1, r1_starts)):
            if reports[f, r, 1 - mode[r]]:
                mode[r] = 1 - mode[r]
                lst.append(f)

    # Expected run-start frames:
    # R0: setup->1 (len 1), 2 (len 1, INC->2), 3 (len 2), 5 (len 2), 7 (len 2, INC->3),
    #     9 (len 3), 12 (len 3), 15 (len 3, DEC->2), 18 (len 2), then holds at len 2 forever:
    #     20, 22, 24, 26, 28, 30
    expected_r0 = [1, 2, 3, 5, 7, 9, 12, 15, 18, 20, 22, 24, 26, 28, 30]
    # R1: holds at len 1 from 1..19, then at 19 (DEC R1 start1), 20 (start2: zero branch!),
    #     21 (start3 -> pc=4 INC R1), 22 (start1), 23 (start2 -> q=1), 24 (start3 -> len 2, HALT!),
    #     then holds at len 2 forever: 26, 28, 30
    expected_r1 = list(range(1, 25)) + [26, 28, 30]

    assert r0_starts == expected_r0, (r0_starts, expected_r0)
    assert r1_starts == expected_r1, (r1_starts, expected_r1)

    # Verify post-halt memory state (pc=5, phase=0, q=(2,2) for both registers) from frame 25 onward.
    for f in range(25, frames - 2):
        # bits: ready=1, q1=0, q3=0 for both regs, pc[5]=1 (index 11), ph1=0, ph2=0
        assert memory[f, 0] is True
        assert memory[f, 3] is False and memory[f, 4] is False
        assert memory[f, 5] is False and memory[f, 6] is False
        assert memory[f, 11] is True
        assert memory[f, 12] is False and memory[f, 13] is False

    return len(c.stations), sum(c.gates), r0_starts, r1_starts


def check_loop_and_both_transfers(old_waiters_first, frames=140):
    """Verify backward loops and both transfer directions (R0->R2->R1 and R1->R2->R0)."""
    # 3-register program (R0 = left stack, R1 = right stack, R2 = scratch):
    #   0: INC R0 -> 1                 (1, 0, 0)
    #   1: INC R0 -> 2                 (2, 0, 0)
    #   2: DEC R0 (pos->3, zero->4)    loop 1: drain R0 into R2 (backward edge 3 -> 2)
    #   3: INC R2 -> 2
    #   4: DEC R2 (pos->5, zero->6)    loop 2: transfer R2 -> R1 (direction 1, backward edge 5 -> 4)
    #   5: INC R1 -> 4                 reaches (0, 2, 0)
    #   6: DEC R1 (pos->7, zero->8)    loop 3: drain R1 into R2 (backward edge 7 -> 6)
    #   7: INC R2 -> 6
    #   8: DEC R2 (pos->9, zero->10)   loop 4: transfer R2 -> R0 (direction 2, backward edge 9 -> 8)
    #   9: INC R0 -> 8                 reaches (2, 0, 0)
    #  10: HALT
    code = [
        ("INC", 0, 1),
        ("INC", 0, 2),
        ("DEC", 0, 3, 4),
        ("INC", 2, 2),
        ("DEC", 2, 5, 6),
        ("INC", 1, 4),
        ("DEC", 1, 7, 8),
        ("INC", 2, 6),
        ("DEC", 2, 9, 10),
        ("INC", 0, 8),
        ("HALT",),
    ]
    c = FinProgCompiler(3, code).compile()
    _, reports, _, memory = simulate(c, old_waiters_first, frames)

    # Extract exact run lengths from consecutive detector-report start frames for each register.
    starts_by_reg = [[], [], []]
    mode = [0, 0, 0]
    for f in range(1, frames - 2):
        for r in range(3):
            if reports[f, r, 1 - mode[r]]:
                mode[r] = 1 - mode[r]
                starts_by_reg[r].append(f)

    # Verify HALT reached (pc == 10 is bit pc_offset + 9) and holds (R0=2, R1=0, R2=0).
    halt_bit = c.pc_offset + 9
    halt_frames = [f for f in range(1, frames - 2) if memory[f, halt_bit]]
    assert halt_frames, "loop/transfer program did not reach HALT within frame budget"
    first_halt = halt_frames[0]
    # All frames after first_halt stay in HALT.
    assert all(memory[f, halt_bit] for f in range(first_halt, frames - 2))

    # Check intermediate transfer peak: R1 reached run length 3 (value 2) before returning to 1 (value 0),
    # R2 reached run length 3 (value 2) twice (once per direction), and R0 returned to run length 3 (value 2).
    def run_lengths(st):
        return [st[i + 1] - st[i] for i in range(len(st) - 1)]

    r0_lens = run_lengths(starts_by_reg[0])
    r1_lens = run_lengths(starts_by_reg[1])
    r2_lens = run_lengths(starts_by_reg[2])
    assert max(r0_lens) == 3 and max(r1_lens) == 3 and max(r2_lens) == 3, (r0_lens, r1_lens, r2_lens)
    # R0 trajectory visits values 0->1->2->1->0->1->2 (run lengths 1->2->3->2->1->2->3).
    assert r0_lens[-1] == 3 and r0_lens[-2] == 3, r0_lens
    assert r1_lens[-1] == 1 and r1_lens[-2] == 1, r1_lens
    assert r2_lens[-1] == 1 and r2_lens[-2] == 1, r2_lens
    # Check distinct phases: R0 drops back to 1 (value 0) while R1 hits 3 (value 2), then R0 returns to 3.
    r0_zero_after_peak = [f for f, l in zip(starts_by_reg[0], r0_lens) if f > 15 and l == 1]
    r1_peak_frames = [f for f, l in zip(starts_by_reg[1], r1_lens) if l == 3]
    r0_final_peak = [f for f, l in zip(starts_by_reg[0], r0_lens) if f > max(r1_peak_frames) and l == 3]
    assert r0_zero_after_peak and r1_peak_frames and r0_final_peak
    assert min(r0_zero_after_peak) < min(r1_peak_frames) < min(r0_final_peak)
    return len(c.stations), sum(c.gates), first_halt


def main():
    for order in (False, True):
        check_detector_tie(order)
    print("PASS detector transit (rank 0) precedes simultaneous probe (rank 1) in both orders")

    for order in (False, True):
        st, g, mem, bnd = check_single_counter(order, 17)
        label = "old-waiters-first" if order else "arrivals-first"
        print(f"PASS 1-counter ({label}): {st} stations, {g} gates, {mem} memory arrivals, starts {bnd}")

    try:
        check_single_counter(False, 17, corrupt=True)
    except AssertionError as exc:
        assert "frame 0 detector report missing at (r=0, side=1)" in str(exc), str(exc)
        print(f"PASS negative control (shortened detector transit rejected): {exc}")
    else:
        raise AssertionError("corrupt control unexpectedly passed")

    for order in (False, True):
        st, g, r0, r1 = check_two_register_protocol(order, 34)
        label = "old-waiters-first" if order else "arrivals-first"
        print(
            f"PASS 2-register 3-start protocol ({label}): {st} stations, {g} gates, "
            f"R0 len->(0->1->2->1), R1 len->(DEC 0 branch->1->HALT)"
        )

    for order in (False, True):
        st, g, halt_f = check_loop_and_both_transfers(order, 140)
        label = "old-waiters-first" if order else "arrivals-first"
        print(
            f"PASS 3-register loops & both transfer directions ({label}): "
            f"{st} stations, {g} gates, (2,0,0)->(0,2,0)->(2,0,0) HALT at frame {halt_f}"
        )


if __name__ == "__main__":
    main()
