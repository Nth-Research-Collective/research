#!/usr/bin/env python3
"""Stdlib-only exact finite checks for the two-nonsingleton-fibres paper.

Universal claims are proved in paper/main.tex and verified in Lean 4
(lean/Challenge.lean, lean/Solution.lean, lean/Match.lean). This script checks:
1. Degree-4 positive control: A4 with kernel type (2,2) synchronizes (min rank 1).
2. Degree-4 negative control: imprimitive C4 with the same map has min rank 2.
3. Degree-9 grid remark: S3 wr S2 with rank-3 Latin-square map (kernel (3,3,3))
   fails to synchronize (min rank 3), and every singular element of the generated
   monoid satisfies the paper's graph, edge, palette, and three-colour identities.
"""

from collections import Counter, deque
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compose(u, v):
    return tuple(u[x] for x in v)


def edge_pair(x, y):
    return (x, y) if x < y else (y, x)


def image(u, subset):
    return frozenset(u[i] for i in subset)


def is_connected(vertices, edges):
    reached = {min(vertices)}
    for _ in vertices:
        reached |= {i for i in vertices if any(edge_pair(i, j) in edges for j in reached)}
    return reached == vertices


def minimum_rank(vertices, generators):
    """Traverse the images of the full set under all words in generators."""
    queue = deque([vertices])
    seen = {vertices}
    while queue:
        current = queue.popleft()
        for generator in generators:
            nxt = frozenset(generator[x] for x in current)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return min(map(len, seen))


def check_group(group, vertices):
    require(tuple(sorted(vertices)) in group, "identity missing")
    require(all(frozenset(g) == vertices for g in group), "nonpermutation")
    require(all(compose(g, h) in group for g in group for h in group), "not closed")
    require({g[0] for g in group} == vertices, "not transitive")


def check_degree_four_controls():
    vertices = frozenset(range(4))
    f = (0, 1, 0, 1)
    require(sorted(Counter(f).values()) == [2, 2], "wrong kernel type")

    a4 = frozenset(
        g for g in permutations(range(4))
        if sum(g[i] > g[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0
    )
    check_group(a4, vertices)
    require(len(a4) == 12, "wrong order for A4")
    require({(g[0], g[1]) for g in a4} == set(permutations(vertices, 2)),
            "A4 is not 2-transitive")
    g = (0, 2, 3, 1)
    require(g in a4, "reset word uses an invalid generator")
    require(compose(f, compose(g, f)) == (0, 0, 0, 0), "reset word fails")
    rank_a4 = minimum_rank(vertices, (*sorted(a4), f))
    require(rank_a4 == 1, "positive control does not synchronize")

    c4 = frozenset(tuple((x + k) % 4 for x in range(4)) for k in range(4))
    check_group(c4, vertices)
    for generator in (*sorted(c4), f):
        require(all((i % 2 == j % 2) == (generator[i] % 2 == generator[j] % 2)
                    for i in vertices for j in vertices), "parity classes are not permuted")
    rank_c4 = minimum_rank(vertices, (*sorted(c4), f))
    require(rank_c4 == 2, "imprimitive negative control has wrong rank")
    print(f"PASS: degree-4 controls (kernel (2,2)): A4 min rank {rank_a4}, C4 min rank {rank_c4}")


def check_degree_nine_grid():
    points = tuple(product(range(3), repeat=2))
    vertices = frozenset(range(len(points)))
    all_pairs = set(combinations(sorted(vertices), 2))
    grid_edges = {
        (i, j) for i, j in all_pairs
        if any(a == b for a, b in zip(points[i], points[j]))
    }

    group = set()
    perms3 = tuple(permutations(range(3)))
    for p, q, swap in product(perms3, perms3, range(2)):
        group.add(tuple(points.index((p[i], q[j])[::1 - 2 * swap]) for i, j in points))
    check_group(group, vertices)
    require(len(group) == 72, "wrong order for S3 wr S2")

    for orbital in (grid_edges, all_pairs - grid_edges):
        i, j = min(orbital)
        require({edge_pair(g[i], g[j]) for g in group} == orbital, "pair orbit mismatch")
        require(is_connected(vertices, orbital), "orbital graph not connected")

    f = tuple(points.index((0, (x + y) % 3)) for x, y in points)
    require(sorted(Counter(f).values()) == [3, 3, 3], "wrong grid kernel type")
    letters = group | {f}
    require(all(edge_pair(u[i], u[j]) in grid_edges for u in letters for i, j in grid_edges),
            "generator fails to preserve grid adjacency")

    monoid = set(letters)
    queue = deque(monoid)
    while queue:
        v = queue.popleft()
        for u in letters:
            w = compose(u, v)
            if w not in monoid:
                monoid.add(w)
                queue.append(w)

    rank = lambda u: len(set(u))
    t = min(monoid, key=rank)
    r = rank(t)
    require(r == 3, f"expected minimum rank 3 on grid, got {r}")

    im_t = frozenset(t)
    colourings = {compose(t, u) for u in monoid}
    cliques = {image(v, im_t) for v in monoid}
    require(all(len(c) == r and image(p, c) == im_t for p in colourings for c in cliques),
            "Lemma 2(a) rainbow failure")
    require(all(any(p[i] != p[j] for p in colourings) and any(i in c and j not in c for c in cliques)
                for i, j in permutations(vertices, 2)), "Lemma 2(b,c) separation failure")
    require(all(Counter(p) == Counter({i: len(vertices) // r for i in im_t}) for p in colourings),
            "Lemma 3 balance failure")

    non_merge = {(i, j) for i, j in all_pairs if all(p[i] != p[j] for p in colourings)}
    require(non_merge == grid_edges, "non-merger graph differs from 3x3 grid")
    nbrs = [{y for y in vertices if edge_pair(x, y) in non_merge} for x in sorted(vertices)]
    k = len(nbrs[0])
    require(all(len(nv) == k for nv in nbrs), "graph not regular")
    require(all(len(nbrs[x] - nbrs[y]) >= 2 for x, y in permutations(vertices, 2)),
            "Lemma 4 neighbourhood gap failure")

    def induced_edges(subset):
        return sum(i in subset and j in subset for i, j in non_merge)

    for size in range(len(vertices) + 1):
        for subset_tuple in combinations(vertices, size):
            subset = set(subset_tuple)
            require(induced_edges(vertices - subset) == len(non_merge) - k * len(subset) + induced_edges(subset),
                    "regular complement edge identity failure")

    singular_count = 0
    for v in monoid:
        if rank(v) == len(vertices):
            continue
        singular_count += 1
        counts = Counter(v)
        s_set = {x for x in vertices if counts[v[x]] == 1}
        k_set = vertices - s_set
        l_set = vertices - image(v, s_set)
        a_set = image(v, k_set)
        require(2 * induced_edges(l_set) >= 2 * induced_edges(k_set) >= 2 * len(k_set) - len(a_set) > len(l_set),
                "Proposition 5 edge inequality failure")
        for p in colourings:
            require(Counter(p[y] for y in l_set) == Counter(p[v[x]] for x in k_set),
                    "Proposition 6 palette identity failure")
        require(any(len(image(p, a_set)) >= 3 for p in colourings),
                "Corollary 7 three-colour separation failure")

    print(
        f"PASS: degree-9 grid (S3 wr S2, order {len(group)}, monoid size {len(monoid)}, "
        f"min rank {r}, {singular_count} singular maps, {len(colourings)} colourings)"
    )


if __name__ == "__main__":
    check_degree_four_controls()
    check_degree_nine_grid()
