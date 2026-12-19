"""Exact small checks of partial exposures, repeated-walk simplification
and the spare-tail hit bound. Standard library only.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial

counts = Counter()


def walks():
    # Enumerate all closed walks from 0, with repeated interior points
    # and revisits to 0 allowed but no self arcs.
    for length in range(2, 9):
        for rest in product(range(4), repeat=length-1):
            walk = (0,) + rest + (0,)
            edges = list(zip(walk, walk[1:]))
            if any(x == y for x, y in edges):
                continue
            vertices = [0]
            kept = []
            for j, (x, y) in enumerate(edges):
                assert vertices[-1] == x
                if not y:
                    kept.append(j)
                    break
                if y in vertices:
                    cut = vertices.index(y)
                    vertices = vertices[:cut+1]
                    kept = kept[:cut]
                else:
                    vertices.append(y)
                    kept.append(j)
            assert len(vertices) >= 2 and len(vertices) == len(set(vertices))
            assert [edges[j] for j in kept] == list(zip(vertices, vertices[1:]+[0]))
            # A threshold can designate repeated occurrences of a cell
            # differently. Retaining edge occurrences still gives a subset.
            for seed in range(4):
                chord = [(x+seed+1) % 4 != y for x, y in edges]
                assert sum(chord[j] for j in kept) <= sum(chord)
            counts['closed_walks'] += 1


def spare_tail():
    # A functional graph with successive disjoint extended spine supports.
    # Each branch merges into the same reservoir before its first exit.
    for h in range(1, 7):
        n = 4*h*5
        successor = {x: (x+1) % n for x in range(n)}
        hit = {x: x//(4*h) for x in range(n) if x % (4*h) < 3*h}
        for i in range(5):
            for j in range(h):
                x = n+i*h+j
                successor[x] = 4*h*i+j
                hit[x] = i
        for start in successor:
            x = start
            seen = set()
            for length in range(1, 2*n+1):
                if x in hit:
                    seen.add(hit[x])
                assert (len(seen)-1)*h <= length
                x = successor[x]
                counts['path_hits'] += 1


def partial_probes():
    # Labels 0,1,2,3 are protected, in two groups. Reveal one
    # reserve, then a probe, then expose the slot of an unused
    # specified nonprotected name and make another probe adaptively.
    # Inspect the laws conditional on every resulting history.
    n = 8
    H = defaultdict(Counter)
    G = defaultdict(Counter)
    protected = set(range(4))
    for p in permutations(range(n)):
        def answer(x):
            return -1 if x in protected else x
        reserve = p[0]
        probe_slot = 1 + (reserve % 3)
        reply = answer(p[probe_slot])
        selected = min(set(range(4, n)) - {reserve, reply})
        place = p.index(selected)
        live = sorted(set(range(n)) - {0, probe_slot, place})
        new_slot = live[(reply+place) % len(live)]
        new_reply = answer(p[new_slot])
        key = (reserve, probe_slot, reply, selected, place, new_slot, new_reply)
        live.remove(new_slot)
        unused = sorted(set(range(4, n)) - {reserve, reply, selected, new_reply})
        if unused:
            H[(key, tuple(live))][p.index(unused[0])] += 1
        # Reveal protected group slot sets only. Any group not hit
        # by the reserve must still be uniformly permuted independently.
        untouched = [pair for pair in ((0, 1), (2, 3)) if reserve not in pair]
        slots = tuple(tuple(sorted(p.index(x) for x in pair)) for pair in untouched)
        labels = tuple(tuple(p[j] for j in row) for row in slots)
        G[(key, slots)][labels] += 1
    for (_, live), table in H.items():
        assert sorted(table) == list(live) and len(set(table.values())) == 1
        counts['probe_histories'] += 1
    for (_, slots), table in G.items():
        assert len(table) == factorial(2)**len(slots) and len(set(table.values())) == 1
        counts['group_histories'] += 1


if __name__ == '__main__':
    walks()
    spare_tail()
    partial_probes()
    print('PASS tiny', ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
