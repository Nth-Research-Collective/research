#!/usr/bin/env python3
"""Check finite certificates for the double arithmetic progression constructions."""

import argparse
from collections import Counter
from itertools import accumulate, islice, product
import json
from pathlib import Path
import re


BASE, D, M, GROUPS = 68, 30, 352, 11
BINBASE = 9


class CheckFailed(ValueError):
    pass


def require(test, message):
    if not test:
        raise CheckFailed(message)


def seed_images(g, t):
    require(len(g) == len(t) == BASE + 1, "seed table sizes")
    images = []
    for a in range(D + 1):
        h = [gi + 15 * min(ti, 3*a) for gi, ti in zip(g, t)]
        require(h[0] == 0 and h[-1] == 150 + 45*a, f"endpoints: {a}")
        images.append(tuple(y - x for x, y in zip(h, h[1:])))
        require(all(0 <= child <= D for child in images[-1]), f"digit range: {a}")
    require(images[D][0] == D, "seed first digit")
    for i, cutoff in enumerate(t[:-1]):
        require(cutoff in (0, 90) or cutoff % 3, f"clipping residue: {i}")
    return images


def seed_separation(g):
    # Enumerate by starting residue and nonzero step, rather than by midpoint.
    for i, step in product(range(BASE), range(1, BASE)):
        _, j, k = ((i + v*step) % BASE for v in range(3))
        require((g[i] - 2*g[j] + g[k]) % 15 != 0, f"seed separation: {i}, {step}")


def address_groups(s):
    require(len(s) == 32 and all(0 <= r < M for r in s), "address bounds")
    require({r % 32 for r in s} == set(range(32)), "not a transversal")
    groups = [sorted((r + 32*p) % M for r in s) for p in range(GROUPS)]
    require(sorted(sum(groups, [])) == list(range(M)), "not a partition")
    for p, group in enumerate(groups):
        subset = set(group)
        for mid, first in product(group, repeat=2):
            if first != mid:
                require((2*mid-first) % M not in subset, f"address triple: {p}, {first}, {mid}")
    return groups


def binary_images(rows):
    require(len(rows) == 2 and all(len(row) == BINBASE for row in rows), "binary row shape")
    require(all(c in "01" for row in rows for c in row), "binary digits")
    images = [tuple(map(int, row)) for row in rows]
    require(images[0][0] == 0, "binary first digit")
    counts = [tuple(accumulate(row, initial=0)) for row in images]
    require(tuple(row[-1] for row in counts) == (3, 6), "binary row counts")
    return images, counts


def binary_signatures(images, counts):
    survivors = []
    wanted = {(i, 0, (b,)*4) for i, b in product(range(BINBASE), range(2))}
    for i, step in product(range(BINBASE), repeat=2):
        residues = [(i + v*step) % BINBASE for v in range(4)]
        for parents in product(range(2), repeat=4):
            if len({images[p][r] for p, r in zip(parents, residues)}) != 1:
                continue
            u = [counts[p][r] for p, r in zip(parents, residues)]
            if len({(y-x) % 3 for x, y in zip(u, u[1:])}) == 1:
                survivors.append((i, step, parents))
    actual = set(survivors)
    require(actual == wanted, f"binary signature: extra {min(actual-wanted, default=None)}, "
            f"missing {min(wanted-actual, default=None)}")
    totals = Counter(step for _, step, _ in survivors)
    return [totals[step] for step in range(BINBASE)]


def digits(n, base):
    if n < 0:
        raise ValueError("index must be nonnegative")
    result = []
    while n:
        n, d = divmod(n, base)
        result.append(d)
    return reversed(result)


def addresses(groups):
    address = [None] * M
    for p, group in enumerate(groups):
        for ell, r in enumerate(group):
            address[r] = (p, ell)
    return address


def color(n, seed, address):
    a, r = D, 0
    for d in digits(n, BASE):
        q, r = divmod(BASE*r+d, M)
        a = seed[a][q]
    p, ell = address[r]
    return p, int(ell <= a)


def bit(n, rows):
    x = 0
    for d in digits(n, BINBASE):
        x = rows[x][d]
    return x


def expand(images, initial, depth):
    word = (initial,)
    for _ in range(depth):
        word = tuple(a for x in word for a in images[x])
    return word


def rank_controls(seed, address, rows):
    # Complete local check of the two cuts over all letters and addresses.
    for a in range(D + 1):
        counts = Counter()
        for p, ell in address:
            yes = int(ell <= a)
            require(counts[p, yes] == (ell if yes else ell-1-a), f"local rank: {a}, {p}, {ell}")
            counts[p, yes] += 1
        for p in range(GROUPS):
            require(counts[p, 1] == a+1 and counts[p, 0] == 31-a, f"block counts: {a}, {p}")

    # Cross-check the digit machine with explicit expansion. These are point tests.
    letters = expand(seed, D, 2)
    tested = [0, 1, M-1, M, BASE*M-1, BASE*M, M*BASE+1, M*len(letters)-1]
    for n in tested:
        q, r = divmod(n, M)
        p, ell = address[r]
        require(color(n, seed, address) == (p, int(ell <= letters[q])), f"color DFA: {n}")
    for n, expected in enumerate(expand(rows, 0, 3)):
        require(bit(n, rows) == expected, f"binary DFA: {n}")

    # Positive steps with zero residue must descend to a nonzero parent step.
    for base, start, length in ((BASE, BASE-1, 3), (M, M-1, 3), (BINBASE, BINBASE-1, 4)):
        qr = [divmod(start + i*base, base) for i in range(length)]
        require(qr == [(i, base-1) for i in range(length)], f"positive step at boundary: {base}")


def rejection(fn, error):
    try:
        fn()
    except CheckFailed as exc:
        require(str(exc).startswith(error), f"expected {error}, got {exc}")
    else:
        raise CheckFailed(f"accepted corruption for {error}")


def negative_controls(g, t):
    # Change one seed-table entry and retain the endpoint identities.
    bad = list(g)
    bad[1] = -1
    rejection(lambda: seed_images(bad, t), "digit range")
    rejection(lambda: seed_separation([0]*(BASE+1)), "seed separation")
    rejection(lambda: address_groups(range(32)), "address triple")
    bad_rows, bad_counts = binary_images(("001001100", "110011101"))
    rejection(lambda: binary_signatures(bad_rows, bad_counts), "binary signature")


def check_liu_tables(path, g, t):
    # The first table in the upstream file contains these rows followed by other tables.
    with path.open(encoding="utf-8") as file:
        first = "".join(islice(file, 10))
    for name, expected in (("G", g), ("T", t)):
        match = re.search(rf"^{name}[ \t]+([0-9 \t\n]+)", first, flags=re.M)
        require(match and list(map(int, match[1].split())) == expected, f"Liu source mismatch: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path, default=Path(__file__).with_name("tables.json"))
    parser.add_argument("--liu-tables", type=Path, help="optional upstream tables.tex for exact comparison")
    parser.add_argument("--index", type=int, help="print two output colors at this zero-based index")
    args = parser.parse_args()
    data = json.loads(args.tables.read_text(encoding="utf-8"))
    g, t, s, binary = (data[k] for k in ("G", "T", "S", "binary"))
    seed = seed_images(g, t)
    seed_separation(g)
    groups = address_groups(s)
    rows, counts = binary_images(binary)
    result = binary_signatures(rows, counts)
    address = addresses(groups)
    rank_controls(seed, address, rows)
    negative_controls(g, t)
    if args.liu_tables:
        check_liu_tables(args.liu_tables, g, t)
        print("Liu tables: both 69-entry arrays match exactly")
    print(f"Seed: {31*68} digits and {68*67} residue tests")
    print(f"Addresses: 11 translates, {11*32*31} nonconstant residue tests")
    print(f"Binary: {9*9*16} signatures, survivors by step residue {result}")
    print(f"Controls: {31*352} local ranks, digit and descent checks, four corruptions rejected")
    if args.index is not None:
        print(f"Index {args.index}: color {color(args.index, seed, address)}, bit {bit(args.index, rows)}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (CheckFailed, OSError, ValueError, TypeError, KeyError) as error:
        raise SystemExit(f"FAIL: {error}") from None
