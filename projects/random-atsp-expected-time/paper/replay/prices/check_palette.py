"""Replay of reservoir charging under overlapping layer supports.

Use a successor chain. Layers have disjoint extended spines internally
but may overlap other layers, and different walks use common reservoirs.
"""
from collections import Counter
from random import Random

rng = Random(4701)
counts = Counter()


def clean(walk):
    stack = []
    for v in walk:
        if stack and v == stack[0]:
            assert len(stack) >= 2
            edges = set(zip(walk, walk[1:]))
            assert set(zip(stack, stack[1:] + stack[:1])) <= edges
            return stack
        if v in stack:
            del stack[stack.index(v)+1:]
        else:
            stack.append(v)
    raise AssertionError("walk did not return")


def run(h, size):
    levels = [(h, size*4), (2*h, size)]
    Q = 4*h+1
    limit = 4*h*size*4
    load = Counter()
    switches = []
    anchors = set()
    for _ in range(size*2*h):
        frozen = {r for r, a in load.items() if a == Q}
        top = min(i for i in range(levels[0][1])
                  if (0, i) not in frozen and
                  any(4*h*i+j not in anchors for j in range(h, 2*h)))
        a = min(4*h*top+j for j in range(h, 2*h) if 4*h*top+j not in anchors)
        anchors.add(a)
        low = min(i for i in range(levels[1][1]) if (1, i) not in frozen)
        # The two layers deliberately overlap. Loops at chord cells
        # are avoided by parity of their endpoints.
        u = 4*h*top
        v = 8*h*low
        walk = list(range(a, u+2*h+2)) + list(range(v, v+4*h+2)) + list(range(u, a+1))
        assert all(x != y for x, y in zip(walk, walk[1:]))
        used = {(0, top), (1, low)}
        assert not (used & frozen)
        load.update(used)
        cycle = clean(walk)
        assert cycle[0] == a
        assert len(cycle) == len(set(cycle))
        switches.append((set(cycle), used))
        counts["routes"] += 1
    assert max(load.values()) == Q
    freq = Counter(v for vset, _ in switches for v in vset)
    assert max(freq.values()) <= 2*Q
    for _ in range(300):
        paths = []
        for _ in range(rng.randint(0, 4)):
            i = rng.randrange(limit)
            paths.append(range(i, min(limit, i+rng.randint(1, 10*h))))
        extras = set(rng.sample(range(limit), rng.randrange(4)))
        F = extras.union(*paths)
        marked = set()
        for level, (q, k) in enumerate(levels):
            hit = {(level, v//(4*q)) for v in F if v < k*4*q and v % (4*q) < 3*q}
            assert (len(hit)-len(paths)-len(extras))*q <= sum(map(len, paths))
            marked.update(hit)
        affected = 0
        for points, used in switches:
            if points & F:
                assert marked & used
                affected += 1
        assert affected <= sum(load[v] for v in marked) <= len(marked)*Q
        counts["deletion_sets"] += 1


if __name__ == "__main__":
    for h in range(2, 8):
        for size in range(5, 10):
            run(h, size)
    print("PASS palette", " ".join(f"{k}={counts[k]}" for k in sorted(counts)))
