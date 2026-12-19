"""Exact finite checks for the probe and rejection rules in Section 17.

The first test groups actual completed tables by their *visible* records,
including slot hits, misses and queries in two different states. It checks
all one-step transitions from every reachable record. The second test
checks positive rejection witnesses, hidden-slot traversal and the weight
of forcing only the last return. Python 3, standard library, no sampling.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations
from math import factorial, perm


# Negative labels are anonymous slots. Columns are indexed by their
# common holders for ordinary names, and by state-zero holders otherwise.
ORDINARY = frozenset(range(4))
SLOTS = (-1, -2)
INITIAL = ({-1: 4, 4: -1, 5: -2}, {-1: -2, 4: 4, 5: -1})
EXCEPTIONS = (4, 5)


def physical(label, names):
    return label if label >= 0 else names[-1 - label]


def worlds():
    """Independent uniform injections and residual bijections."""
    result = []
    for names in permutations(sorted(ORDINARY), len(SLOTS)):
        columns = sorted(set(range(6)) - {names[0], 4, 5})
        rows = sorted(set(range(6)) - {*names, 4})
        for values in permutations(rows):
            pairings = []
            for initial in INITIAL:
                q = dict(zip(columns, values))
                for column, row in initial.items():
                    q[physical(column, names)] = physical(row, names)
                assert sorted(q.values()) == list(range(6))
                pairings.append(q)
            result.append((names, pairings))
    return result


def check_injections():
    # The data of a record consist of learned names, names barred from
    # slots, and newly paired columns with their outputs. No full wiring
    # or subsequent acceptance test is part of this record.
    full = worlds()
    root = ((None, None), frozenset(), ())
    groups = {root: frozenset(range(len(full)))}
    pending = deque([root])
    counts = Counter()

    def add(record, members):
        ids = frozenset(members)
        if record in groups:
            assert groups[record] == ids
        else:
            groups[record] = ids
            pending.append(record)

    while pending:
        rec = pending.popleft()
        shown, barred, extra = rec
        ids = groups[rec]
        hidden = [i for i, x in enumerate(shown) if x is None]
        pool = ORDINARY.difference(shown, barred)
        u = 3 - len(extra)
        assert len(ids) == perm(len(pool), len(hidden)) * factorial(u)
        injection_counts = Counter()
        for j in ids:
            names, pairings = full[j]
            assert all(x is None or x == names[i] for i, x in enumerate(shown))
            assert not barred.intersection(names)
            for col, value in extra:
                assert all(q[physical(col, names)] == value for q in pairings)
            injection_counts[names] += 1
        # Every allowed injection has all u! different completions left.
        assert len(injection_counts) == perm(len(pool), len(hidden))
        assert set(injection_counts.values()) == {factorial(u)}

        def reveal(i, name, members):
            observed = list(shown)
            observed[i] = name
            add((tuple(observed), barred, extra), members)

        for i in hidden:
            by_name = defaultdict(list)
            for j in ids:
                by_name[full[j][0][i]].append(j)
            assert set(by_name) == pool
            for name, members in by_name.items():
                assert len(members) * len(pool) == len(ids)
                reveal(i, name, members)
                counts['probe'] += 1

        for name in pool:
            by_slot = defaultdict(list)
            for j in ids:
                names = full[j][0]
                slot = names.index(name) if name in names else None
                by_slot[slot].append(j)
            for i in hidden:
                assert len(by_slot[i]) * len(pool) == len(ids)
                reveal(i, name, by_slot[i])
                counts['membership hit'] += 1
            misses = by_slot[None]
            assert len(misses) * len(pool) == (len(pool) - len(hidden))*len(ids)
            if misses:
                add((shown, barred | {name}, extra), misses)
                counts['membership miss'] += 1

        # State one interchanges the two nonordinary assigned columns.
        # A named slot always keeps its symbolic alias, even after a reveal.
        for state in (0, 1):
            known = {**INITIAL[state], **dict(extra)}
            for row in SLOTS + tuple(sorted(barred)) + EXCEPTIONS:
                col = 9 - row if state and row in EXCEPTIONS else row
                by_value = defaultdict(list)
                for j in ids:
                    names, pairings = full[j]
                    val = pairings[state][physical(col, names)]
                    if val in names:
                        val = SLOTS[names.index(val)]
                    by_value[val].append(j)
                if col in known:
                    assert set(by_value) == {known[col]}
                    counts['old query'] += 1
                    continue
                assert u > 0
                unavailable = {4, *shown, *dict(extra).values()}
                for val in range(6):
                    members = by_value.get(val, [])
                    if val in unavailable:
                        assert not members
                    elif val in pool:
                        assert (len(members) * len(pool) * u ==
                                len(ids) * (len(pool) - len(hidden)))
                    else:
                        # This result could also be forced with weight
                        # 1/u, with no change to the law on hidden names.
                        assert len(members) * u == len(ids)
                        counts['permitted forced return'] += 1
                    if not members:
                        continue
                    counts['fresh query'] += 1
                    if col in SLOTS and shown[-1-col] is None:
                        counts['fresh from anonymous slot'] += 1
                    new_barred = barred | ({val} if val in ORDINARY else set())
                    new_pairs = tuple(sorted(extra + ((col, val),)))
                    add((shown, new_barred, new_pairs), members)
    assert counts['fresh from anonymous slot'] and counts['permitted forced return']
    return len(groups), dict(sorted(counts.items()))


def cycles(p):
    seen = set()
    for v in range(len(p)):
        if v in seen:
            continue
        x, part = v, []
        while x not in seen:
            seen.add(x)
            part.append(x)
            x = p[x]
        assert x == v
        yield part


def check_rejections():
    # Physical representative of a table after membership tests.
    # 0 is a named pivot, 1 and 2 are anonymous slots on its target.
    # 3 is another anonymous slot, with its column still unexposed.
    # Other rows 4,5,6,7 are ruled out of the anonymous slots.
    # Unswitched assignment is the identity in holder coordinates.
    # 6 is exceptional, so querying its column can have exposed 3
    # without exposing 6. We keep it out of the new switch.
    n = 8
    old = {0: 1, 1: 2, 2: 0, 6: 3}
    initial_unused = tuple(sorted(set(range(n)) - set(old)))
    initial_free = tuple(sorted(set(range(n)) - set(old.values())))
    counts = Counter()
    for size in range(4):
        for keys in combinations(initial_unused, size):
            for vals in permutations(initial_free, size):
                known = {**old, **dict(zip(keys, vals))}
                free = sorted(set(initial_free) - set(vals))
                cols = sorted(set(initial_unused) - set(keys))
                completions = []
                for images in permutations(free):
                    q = {**known, **dict(zip(cols, images))}
                    completions.append(tuple(q[c] for c in range(n)))
                assert len(completions) == factorial(len(cols))
                for num in range(1, 4):
                    for marks in permutations(sorted(set(free) - {6}), num):
                        support = (0,) + marks
                        switch = list(range(n))
                        for v, w in zip(support, support[1:] + support[:1]):
                            switch[v] = w
                        # Accepting with no inquiry must leave the whole
                        # original completion set, including failures.
                        counts['partial table and proposal'] += 1
                        returns = Counter()
                        for q in completions:
                            after = tuple(q[switch[x]] for x in range(n))
                            touched = [c for c in cycles(after) if set(c).intersection(support)]
                            assert all(set(c).intersection(marks) for c in touched)
                            lengths = []
                            for v in marks:
                                trace = dict(known)
                                x = v
                                for t in range(1, n+1):
                                    col = switch[x]
                                    y = q[col]
                                    if x in (1, 2, 3):
                                        counts['steps from anonymous row'] += 1
                                        if col not in trace:
                                            counts['fresh from anonymous row'] += 1
                                    if y == v:
                                        assert col not in trace
                                        assert v not in trace.values()
                                        lengths.append(t)
                                        returns[(v, t, tuple(sorted(trace.items())), col)] += 1
                                        break
                                    trace[col] = y
                                    x = y
                                else:
                                    raise AssertionError("No first return")
                            # Simultaneously for all cutoffs, failure is
                            # equivalent to existence of a positive trace.
                            assert min(lengths) == min(map(len, touched))
                            for cutoff in range(1, n+1):
                                if any(len(c) <= cutoff for c in touched):
                                    assert any(t <= cutoff for t in lengths)
                                    counts['witnessed failed cutoff'] += 1
                                else:
                                    counts['clean cutoff'] += 1
                        for (v, t, prefix, col), closing in returns.items():
                            u = n - len(prefix)
                            # Re-run the partial trace from scratch, with
                            # only the stored old and newly returned pairs.
                            trace = dict(prefix)
                            x = v
                            for _ in range(t-1):
                                x = trace[switch[x]]
                                assert x != v
                            assert switch[x] == col and col not in trace
                            compatible = [q for q in completions
                                          if all(q[c] == y for c, y in prefix)]
                            assert len(compatible) == factorial(u)
                            assert closing == sum(q[col] == v for q in compatible)
                            assert closing * u == len(compatible)
                            if u*3 >= n:
                                assert n * closing <= 3 * len(compatible)
                                counts['3/n valid'] += 1
                            counts['forced final draw'] += 1
    assert counts['fresh from anonymous row'] and counts['3/n valid']
    assert counts['witnessed failed cutoff'] and counts['clean cutoff']
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    records, results = check_injections()
    print("Reachable posterior records:", records)
    print("Exact transitions:", results)
    print("One-switch rejection witnesses:", check_rejections())
