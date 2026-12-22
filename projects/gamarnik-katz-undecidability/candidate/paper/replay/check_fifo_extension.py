#!/usr/bin/env python3
"""Exact stdlib verifier for Appendix A (mixed-capacity FIFO extension).

Checks:
1. Affine update identities for x = 0, 1, 2 and complete NOR/NOT/copy gate
   truth tables under exact Fraction arithmetic.
2. End-to-end compilation and empty-start simulation of a pure deterministic
   2-register mixed-capacity FIFO network (waiting capacities 0 or infinity,
   nominal load < 1 + eta, acyclic fixed finite routes, zero Python control
   logic in the simulator) executing INC, DEC (nonzero and zero branches),
   register switching, and HALT.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import count, product


def check_local_identities():
    for x in (0, 1, 2):
        for change in ((0, 1) if x == 0 else (-1, 0, 1)):
            a = change + int(x > 0)
            assert a in (0, 1, 2)
            assert int(a >= 1) + int(a == 2) == a
            assert max(x - 1, 0) + a == x + change
    for left, right in product((False, True), repeat=2):
        until = -1
        out = []
        for at, dur, present in ((0, 4, left), (1, 4, right), (2, 1, True)):
            if present and at >= until:
                until = at + dur
                out.append(until)
        assert (3 in out) == (not (left or right))
        assert (4 in out) == left
        assert max(out) < 6
    d = F(1, 100)
    assert F(1, 10) + d < F(1, 5)
    assert F(1, 5) + F(1, 5) < 1
    assert 9 * d < 2 and 1 + d < 2
    assert -1 < -1 + F(1, 10) < -1 + F(1, 10) + d < 0
    print("PASS Appendix A affine update, complete gate table, and deadlines")


# --- End-to-end 2-register mixed-capacity FIFO compiler & simulator ---

# Frame length M = 5 gives nominal register load (M + 1 + delta)/M < 1.21 < 1.5 (eta = 1/2).
M = 5
T = 100_000  # 1 time unit = 100,000 ticks
DELTA = 1    # delta = 10^-5 time units
FRAME = M * T


class FIFOStation:
    def __init__(self, name):
        self.name = name
        self.waiting = deque()
        self.active = None
        self.load = 0


class WireOrigin:
    def __init__(self, at, label):
        self.at = at
        self.label = label
        self.edge = None


class GateInput:
    def __init__(self, at, station, duration, zero_cap, label):
        self.at = at
        self.station = station
        self.duration = duration
        self.zero_cap = zero_cap
        self.label = label
        self.after = WireOrigin(at + duration, label + ":after")


class FIFOCompiler:
    """Compile a 2-register program into a pure mixed-capacity FIFO network."""

    def __init__(self):
        self.stations = []
        self.sources = []
        self.inputs = []
        self.gates = 0
        self.registers = [self.station("reg 0"), self.station("reg 1")]

        # Program (7 states, one-hot stages 1..6; stage 0 is all-zero initial state):
        # 0: INC R0  -> (1, 0), next 1
        # 1: INC R0  -> (2, 0), next 2
        # 2: DEC R0  -> (1, 0), next 3 (nonzero)
        # 3: DEC R1  -> (1, 0), next 4 (zero branch!)
        # 4: INC R1  -> (1, 1), next 5
        # 5: DEC R0  -> (0, 1), next 6
        # 6: HALT    -> hold (0, 1) forever
        self.n_mem = 6  # one-hot bits for states 1..6
        self.align = (M - 1) * T + T // 5
        self.memory = [WireOrigin(self.align, f"mem:{i}") for i in range(self.n_mem)]
        self.test_out = []

        # Each register gets M-1 regular infinite-buffer jobs at offset 0.
        for r in range(2):
            for k in range(M - 1):
                self.source(f"reg {r} base {k}", 0, self.registers[r], T, False, None, ("reg", r))
            # Zero-test probe: private source server of duration DELTA shifted earlier by DELTA.
            test_phase = (M - 1) * T + T // 10
            pre = self.station(f"pretest {r}")
            o_pre = WireOrigin(test_phase, f"pretest {r}:out")
            self.source(f"test src {r}", test_phase - DELTA, pre, DELTA, False, o_pre)
            inp = GateInput(test_phase, self.registers[r], DELTA, True, f"test {r}")
            self.inputs.append(inp)
            self.connect(o_pre, inp)
            self.registers[r].load += DELTA
            self.test_out.append(inp.after)

    def station(self, name):
        s = FIFOStation(name)
        self.stations.append(s)
        return s

    def source(self, name, phase, station, duration, zero_cap, origin, tag=None):
        assert 0 <= phase < FRAME and duration > 0
        self.sources.append((name, phase, station, duration, zero_cap, origin, tag))
        station.load += duration

    def connect(self, origin, target):
        assert origin.edge is None, origin.label
        origin.edge = target

    def gate(self, inputs):
        self.gates += 1
        i = self.gates
        t0 = self.align + 6 * i * DELTA
        s = self.station(f"gate {i}")
        after = []
        for j, origin in enumerate(inputs):
            inp = GateInput(t0 + j * DELTA, s, 4 * DELTA, True, f"gate {i} in {j}")
            self.inputs.append(inp)
            self.connect(origin, inp)
            after.append(inp.after)
            s.load += 4 * DELTA
        # Probe arrives at t0 + 2*DELTA via private pre-server of duration DELTA.
        pre = self.station(f"gate {i} preprobe")
        o_pre = WireOrigin(t0 + 2 * DELTA, f"gate {i} preprobe:out")
        self.source(f"gate {i} probe src", t0 + DELTA, pre, DELTA, False, o_pre)
        probe_in = GateInput(t0 + 2 * DELTA, s, DELTA, True, f"gate {i} probe")
        self.inputs.append(probe_in)
        self.connect(o_pre, probe_in)
        s.load += DELTA
        return probe_in.after, after

    def copy(self, wire):
        inv, cont = self.gate([wire[0]])
        wire[0] = cont[0]
        restored, _ = self.gate([inv])
        return [restored]

    def nor(self, *wires):
        origins = [self.copy(w)[0] for w in wires]
        out, _ = self.gate(origins)
        return [out]

    def neg(self, w):
        return self.nor(w)

    def both(self, a, b):
        return self.nor(self.neg(a), self.neg(b))

    def either(self, a, b):
        return self.neg(self.nor(a, b))

    def compile(self):
        # State bits: st[1..6] from memory, st[0] = NOR(st[1..6]).
        mem = [[o] for o in self.memory]
        any_m = mem[0]
        for w in mem[1:]:
            any_m = self.either(any_m, w)
        st = [self.neg(any_m)] + mem

        # Zero test outputs: present iff register == 0.
        is_zero = [[o] for o in self.test_out]
        is_pos = [self.neg(is_zero[0]), self.neg(is_zero[1])]

        # Next state transitions (one-hot st[1..6]):
        # 0 -> 1, 1 -> 2, 2 -> 3 (if R0>0 else 6), 3 -> 4 (if R1==0 else 6), 4 -> 5, 5 -> 6, 6 -> 6
        next_st = [None] * 6
        next_st[0] = self.copy(st[0])                                        # -> 1
        next_st[1] = self.copy(st[1])                                        # -> 2
        next_st[2] = self.both(st[2], is_pos[0])                             # -> 3 (R0 > 0)
        next_st[3] = self.both(st[3], is_zero[1])                            # -> 4 (R1 == 0)
        next_st[4] = self.copy(st[4])                                        # -> 5
        err_branch = self.either(self.both(st[2], is_zero[0]), self.both(st[3], is_pos[1]))
        next_st[5] = self.either(self.either(st[5], st[6]), err_branch)      # -> 6 (HALT)

        # Register delta indicators:
        # R0: INC in states 0, 1; DEC in states 2, 5; HOLD in 3, 4, 6
        # R1: INC in state 4; DEC in state 3; HOLD in 0, 1, 2, 5, 6
        inc0 = self.either(st[0], st[1])
        dec0 = self.either(st[2], st[5])
        hold0 = self.neg(self.either(inc0, dec0))

        inc1 = self.copy(st[4])
        dec1 = self.copy(st[3])
        hold1 = self.neg(self.either(inc1, dec1))

        # For each register r:
        # a = change + 1_{x>0}:
        # a >= 1 iff INC or (HOLD and x > 0)
        # a == 2 iff INC and x > 0
        for r, inc_w, hold_w in ((0, inc0, hold0), (1, inc1, hold1)):
            a_ge1 = self.either(inc_w, self.both(hold_w, is_pos[r]))
            a_eq2 = self.both(inc_w, is_pos[r])
            for k, ind in enumerate((a_ge1, a_eq2)):
                inp = GateInput(FRAME, self.registers[r], T, False, f"reg {r} add {k}")
                self.inputs.append(inp)
                self.connect(self.copy(ind)[0], inp)
                self.registers[r].load += T

        # Connect next-state outputs to next-frame memory alignment, then check deadline after all gates.
        mem_outputs = [self.copy(w)[0] for w in next_st]
        assert (6 * self.gates + 10) * DELTA < T // 5, (self.gates, DELTA, T)
        for i, out in enumerate(mem_outputs):
            root = self.memory[i]
            assert root.edge is not None
            self.connect(out, root.edge)

        # Materialize private positive delay servers for every edge.
        origins = [src[5] for src in self.sources if src[5] is not None]
        origins += [inp.after for inp in self.inputs]
        seen = set()
        for origin in origins:
            if id(origin) in seen or origin.edge is None:
                continue
            seen.add(id(origin))
            target = origin.edge
            delay = (target.at - origin.at) % FRAME
            if delay == 0:
                # Direct hop from a positive-duration pre-server to its zero-place input.
                origin.edge = (None, 0, target)
            else:
                assert 0 < delay < FRAME, (origin.label, target.label, delay)
                d_st = self.station("delay " + origin.label)
                d_st.load = delay
                origin.edge = (d_st, delay, target)

        # Check acyclic class-routing graph and nominal load < 1 + eta (eta = 1/2).
        edges = set()
        for origin in origins:
            if origin.edge is not None:
                d_st, _, target = origin.edge
                if d_st is None:
                    edges.add((origin.label, target.after.label))
                else:
                    edges.add((origin.label, d_st.name))
                    edges.add((d_st.name, target.after.label))
        graph = defaultdict(set)
        deg = Counter()
        verts = set()
        for u, v in edges:
            graph[u].add(v)
            deg[v] += 1
            verts.update((u, v))
        q = deque(v for v in verts if deg[v] == 0)
        vis = 0
        while q:
            u = q.popleft()
            vis += 1
            for v in graph[u]:
                deg[v] -= 1
                if deg[v] == 0:
                    q.append(v)
        assert vis == len(verts), "cyclic class routes in FIFO network"

        max_load = max(F(s.load, FRAME) for s in self.stations)
        assert max_load < F(3, 2), max_load
        return self, max_load


def simulate_fifo(compiled, frames):
    """Pure FIFO discrete-event simulation with 0/infty class capacities."""
    end = frames * FRAME
    events = []
    serial = count()
    reg_pop = {}  # (frame, r) -> regular jobs waiting+active just after batch at frame*FRAME

    def push(t, kind, data):
        if t <= end:
            heappush(events, (t, next(serial), kind, data))

    for name, phase, st, dur, zcap, orig, tag in compiled.sources:
        for t in range(phase, end, FRAME):
            push(t, "arrival", (st, dur, zcap, orig, tag))

    def dispatch(t):
        for st in compiled.stations:
            if st.active is None and st.waiting:
                job = st.waiting.popleft()
                st.active = job
                push(t + job[0], "finish", st)

    while events:
        t = events[0][0]
        batch = []
        while events and events[0][0] == t:
            batch.append(heappop(events))
        incoming = []
        for _, _, kind, data in batch:
            if kind == "arrival":
                incoming.append(data)
                continue
            st = data
            dur, zcap, orig, tag = st.active
            st.active = None
            if orig is not None and orig.edge is not None:
                d_st, delay, target = orig.edge
                if d_st is None:
                    incoming.append((target.station, target.duration, target.zero_cap, target.after, ("input", target.label)))
                else:
                    incoming.append((d_st, delay, False, None, ("delay", target)))
            elif tag is not None and tag[0] == "delay":
                target = tag[1]
                incoming.append((target.station, target.duration, target.zero_cap, target.after, ("input", target.label)))

        if t == end:
            break
        # Arrivals-first FIFO admission: zero-place classes enter iff station is idle and empty.
        for st, dur, zcap, orig, tag in incoming:
            if zcap:
                if st.active is None and not st.waiting:
                    st.waiting.append((dur, zcap, orig, tag))
                # else lost
            else:
                st.waiting.append((dur, zcap, orig, tag))
        dispatch(t)

        if t % FRAME == 0:
            f_idx = t // FRAME
            for r in range(2):
                rs = compiled.registers[r]
                pop = len(rs.waiting) + (1 if rs.active is not None else 0)
                reg_pop[f_idx, r] = pop - (M - 1)
    return reg_pop


def check_e2e_fifo():
    comp, max_load = FIFOCompiler().compile()
    reg_pop = simulate_fifo(comp, 12)
    expected = [
        (0, 0),  # frame 0: start (0, 0), execute INC R0
        (1, 0),  # frame 1: (1, 0), execute INC R0
        (2, 0),  # frame 2: (2, 0), execute DEC R0 (nonzero)
        (1, 0),  # frame 3: (1, 0), execute DEC R1 (zero branch!)
        (1, 0),  # frame 4: (1, 0), execute INC R1
        (1, 1),  # frame 5: (1, 1), execute DEC R0
        (0, 1),  # frame 6: (0, 1), HALT
        (0, 1),  # frame 7..11: bounded hold forever
        (0, 1),
        (0, 1),
        (0, 1),
        (0, 1),
    ]
    for f_idx, exp in enumerate(expected):
        got = (reg_pop[f_idx, 0], reg_pop[f_idx, 1])
        assert got == exp, (f_idx, got, exp)
    print(f"PASS end-to-end 2-register FIFO network: {len(comp.stations)} stations, "
          f"{comp.gates} gates, exact max nominal load {max_load} < 3/2, exact trajectory over 12 frames")


def main():
    check_local_identities()
    check_e2e_fifo()


if __name__ == "__main__":
    main()
