"""Finite exact checks of the chain construction and its support records.

The synthetic reservoirs share the entrance coalescence and exit-order
properties in the proof. Every link uses a specified cell. No random
weight approximation or sampling assertion is used for the theorem.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

rng = Random(610427)
counts = Counter()
M, u, h = 4, 8, 8
nxt = {}
entries = {}
exits = {}
core = defaultdict(set)
for i, j in product(range(M), range(u)):
    r = (i, j)
    spine = [(*r, a) for a in range(4*h)]
    nxt.update(zip(spine, spine[1:]))
    entries[r] = []
    for w in range(6):
        # Duplicate head choices are allowed. Coalescence can occur
        # before the spine as well as on it.
        ent = (*r, -2*w-1)
        merge = (*r, -2*(w//2)-2)
        nxt[ent] = merge
        nxt[merge] = spine[2*(w//2)]
        entries[r].append(ent)
    exits[r] = {c: [spine[k] for k in range(2*h, 3*h)
                    if (k+1) % 2 == c] for c in (0, 1)}
    if u//4 <= j < 3*u//4:
        core[i].update(spine[h:2*h])


def make_link(src, dst, color):
    return rng.choice(exits[src][color]), rng.choice(entries[dst])


inside = {(i, j): make_link((i, j), (i, j+1), 0)
          for i in range(M) for j in range(u-1)}
outside = {(i, j, c): make_link((i, rng.randrange(3*u//4, u)),
                                 (j, rng.randrange(u//4)), c)
           for i, j in permutations(range(M), 2) for c in range(2)}


def lift(cycle, colors):
    crossings = [outside[i, j, c]
                 for i, j, c in zip(cycle, cycle[1:] + cycle[:1], colors)]
    links = []
    for k, i in enumerate(cycle):
        first = crossings[k-1][1][1]
        last = crossings[k][0][1]
        links.extend(inside[i, j] for j in range(first, last))
        links.append(crossings[k])
    order = []
    for k, (tail, _) in enumerate(links):
        x = links[k-1][1]
        path = [x]
        while x != tail:
            x = nxt[x]
            path.append(x)
        assert h <= len(path) <= 4*h
        order.extend(path)
    assert len(order) == len(set(order))
    assert len(order) % 2 == sum(colors) % 2
    support = set(order)
    assert len(links) <= u*M
    assert {x[0] for x in support} == set(cycle)
    for i in cycle:
        assert core[i] <= support
    counts['lifted_cycles'] += 1
    return support, set(links)


def encode(links):
    incoming, outgoing = defaultdict(list), defaultdict(list)
    abstract = {}
    for t, s in links:
        for r in (t[:2], s[:2]):
            abstract.setdefault(r, len(abstract))
        incoming[abstract[s[:2]]].append(s)
        outgoing[abstract[t[:2]]].append(t)
    assert set(incoming) == set(outgoing)
    records = []
    for src in sorted(incoming):
        # Choose one entry. Spend exactly one length per outgoing tail.
        p = [incoming[src][0]]
        end = max(outgoing[src])
        while p[-1] != end:
            p.append(nxt[p[-1]])
        idx = [p.index(t)+1 for t in outgoing[src]]
        assert max(idx) == len(p) <= 4*h
        records.append((incoming[src], idx))
    if any(len(s) != len(t) for s, t in records):
        counts['unbalanced'] += 1
    lengths = sum(len(t) for _, t in records)
    starts = sum(len(s) for s, _ in records)
    assert starts == lengths == len(links)
    # These bijection data involve only the chord indices.
    tail_list = [x for i in sorted(outgoing) for x in outgoing[i]]
    head_list = [x for i in sorted(incoming) for x in incoming[i]]
    tails, heads = defaultdict(list), defaultdict(list)
    for j, x in enumerate(tail_list):
        tails[x].append(j)
    for j, x in enumerate(head_list):
        heads[x].append(j)
    if len(tails) < len(links) or len(heads) < len(links):
        counts['duplicate_endpoints'] += 1
    pair = [(tails[t].pop(), heads[s].pop()) for t, s in links]
    return records, pair


def decode(records, pair, succ):
    support, tails, heads = set(), [], []
    for starts, idx in records:
        path = [starts[0]]
        while len(path) < max(idx):
            path.append(succ[path[-1]])
        support.update(path)
        for x in starts[1:]:
            k = 1
            while x not in path:
                support.add(x)
                x = succ[x]
                k += 1
            assert k <= 4*h
        tails.extend(path[i-1] for i in idx)
        heads.extend(starts)
    return support, {(tails[t], heads[s]) for t, s in pair}


def check_union(selected):
    W = set().union(*(s for s, _ in selected))
    links = set().union(*(e for _, e in selected))
    records, pair = encode(links)
    # An attempted exterior successor query cannot succeed here.
    partial = {x: nxt[x] for x in W if x in nxt and nxt[x] in W}
    assert decode(records, pair, partial) == (W, links)
    counts['support_records'] += 1


if __name__ == '__main__':
    trials = []
    for k in range(2, M+1):
        for group in combinations(range(M), k):
            for rest in permutations(group[1:]):
                for word in product((0, 1), repeat=k):
                    trials.append(lift(group[:1] + rest, word))
    check_union(trials)
    for t in trials:
        check_union([t])
    for s, t in combinations(trials, 2):
        check_union([s, t])
        for first, second in ((s, t), (t, s)):
            a = {v[0] for v in first[0]}
            b = {v[0] for v in second[0]}
            assert len(first[0] - second[0]) >= (u*h//2)*len(a-b)
            counts['ordered_differences'] += 1
    for _ in range(100):
        check_union(rng.sample(trials, rng.randint(3, 40)))
    assert counts['unbalanced'] > 0 and counts['duplicate_endpoints'] > 0
    print('PASS smallscale', ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
