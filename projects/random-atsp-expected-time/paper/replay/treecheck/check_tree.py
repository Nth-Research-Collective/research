#!/usr/bin/env python3
"""Exhaustive small-instance checks for the rectangular tree and path encoding."""

import argparse
from collections import Counter
from itertools import permutations
from math import factorial
from random import Random


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def find_minors(cost):
    """Enumerate every rectangular assignment with the last row removed."""
    n = len(cost)
    best = [None] * n
    match = [None] * n
    multiplicity = [0] * n
    for p in permutations(range(n)):
        free = p[-1]
        value = sum(cost[i][p[i]] for i in range(n - 1))
        if best[free] is None or value < best[free]:
            best[free], match[free], multiplicity[free] = value, p[:-1], 1
        elif value == best[free]:
            multiplicity[free] += 1
    require(max(multiplicity) == 1, "tied minor optimum")
    require(len(set(best)) == n, "tied minor values")
    return best, match


def orient(tree, root):
    """Produce parent pointers and the row-to-child assignment."""
    n = len(tree)
    parent = [None] * n
    matched = [None] * (n - 1)
    seen = {root}
    stack = [root]
    while stack:
        at = stack.pop()
        for to, row in tree[at]:
            if to == parent[at]:
                continue
            require(to not in seen, "cycle in the tight graph")
            seen.add(to)
            parent[to] = at
            matched[row] = to
            stack.append(to)
    require(len(seen) == n, "disconnected tight graph")
    return parent, tuple(matched)


def coordinates(cost):
    n = len(cost)
    minor, minimizer = find_minors(cost)
    d = [value - min(minor) for value in minor]
    u = [min(x + y for x, y in zip(row, d)) for row in cost]
    tight = [
        [j for j in range(n) if cost[i][j] + d[j] == u[i]]
        for i in range(n)
    ]
    tree = [[] for _ in range(n)]
    for i in range(n - 1):
        require(len(tight[i]) == 2, "a rectangular row lacks two tight columns")
        a, b = tight[i]
        tree[a].append((b, i))
        tree[b].append((a, i))

    # Check all n possible free columns, including the original rectangular root.
    for j in range(n):
        _, matched = orient(tree, j)
        require(matched == minimizer[j], "rerooted matching disagrees with brute force")
        require(sum(u[:-1]) - sum(d) + d[j] == minor[j], "wrong minor value")
    require(len(tight[-1]) == 1, "tied last-row minimum")
    root = tight[-1][0]
    parent, matched = orient(tree, root)
    anchor = matched + (root,)
    opt = sum(u) - sum(d)
    require(opt == min(minor[j] + cost[-1][j] for j in range(n)), "wrong optimum")

    # The labels below are columns. A move a -> b uses the row assigned to a.
    row_at = [None] * n
    for i, col in enumerate(anchor):
        row_at[col] = i
    slack = [[cost[i][b] + d[b] - u[i] for b in range(n)] for i in row_at]
    for a in range(n):
        for b in range(n):
            require(slack[a][b] >= 0, "negative slack")
            require((slack[a][b] == 0) == (b in (a, parent[a])), "wrong tight arcs")
    return anchor, parent, slack, opt


def all_encodings(parent, slack):
    """Enumerate unordered disjoint path families and all allowed reconnections."""
    n = len(parent)
    paths = []
    for start in range(n):
        mask = 0
        end = start
        while end is not None:
            mask |= 1 << end
            paths.append((start, end, mask))
            end = parent[end]

    # Every collection is visited once, in increasing path-index order.
    def families(first, used, selected):
        yield selected
        for index in range(first, len(paths)):
            start, end, mask = paths[index]
            if not (mask & used):
                yield from families(index + 1, used | mask, selected + ((start, end),))

    for family in families(0, 0, ()):
        initial = list(range(n))
        for start, end in family:
            here = start
            while here != end:
                initial[here] = parent[here]
                here = parent[here]
        starts = [a for a, _ in family]
        ends = [b for _, b in family]
        for targets in permutations(starts):
            candidate = initial.copy()
            excess = 0
            for source, target in zip(ends, targets):
                # Only nontight arcs may reconnect the paths.
                if target == source or target == parent[source]:
                    break
                candidate[source] = target
                excess += slack[source][target]
            else:
                yield tuple(candidate), len(family), excess


def check_instance(cost):
    n = len(cost)
    anchor, parent, slack, opt = coordinates(cost)
    encoded = {}
    for q, k, excess in all_encodings(parent, slack):
        require(q not in encoded, "duplicate path decomposition")
        encoded[q] = (k, excess)

    # Independently scan all full assignments in the original row coordinates.
    counts = Counter()
    for p in permutations(range(n)):
        q = [None] * n
        for i, source in enumerate(anchor):
            q[source] = p[i]
        excess = sum(cost[i][p[i]] for i in range(n)) - opt
        chords = [(a, b) for a, b in enumerate(q) if b != a and parent[a] != b]
        require(excess >= 0 and (excess == 0) == (p == anchor), "invalid optimum")
        require(sum(slack[a][b] for a, b in chords) == excess, "slack identity failed")
        require(encoded.pop(tuple(q), None) == (len(chords), excess),
                "missing or incorrect encoding")
        counts[len(chords)] += 1
    require(not encoded, "encodings produced nonpermutations")
    require(sum(counts.values()) == factorial(n), "wrong permutation count")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261218)
    parser.add_argument("--trials", type=int, default=5)
    parser.add_argument("--max-n", type=int, default=8)
    args = parser.parse_args()
    if args.trials < 1 or args.max_n < 2:
        parser.error("need --trials >= 1 and --max-n >= 2")
    rng = Random(args.seed)
    print(f"seed={args.seed} trials_per_n={args.trials}")
    matrices = total = 0
    for n in range(2, args.max_n + 1):
        counts = Counter()
        for trial in range(args.trials):
            cost = [[rng.getrandbits(60) for _ in range(n)] for _ in range(n)]
            try:
                counts.update(check_instance(cost))
            except AssertionError as error:
                raise AssertionError(f"n={n}, zero-based trial={trial}: {error}") from error
            matrices += 1
        total += sum(counts.values())
        print(f"n={n} full_assignments={sum(counts.values())} "
              f"counts_by_k={[counts[i] for i in range(n+1)]}")
    print(f"PASS matrices={matrices} rerootings={sum(range(2, args.max_n+1))*args.trials} "
          f"full_assignments={total}")


if __name__ == "__main__":
    main()
