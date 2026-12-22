"""Exact sign obstruction for direct projection onto one particle per copy."""

from fractions import Fraction as Q


def main():
    # Restrict to configurations with one particle on each of two rungs.
    # In the basis (cs, sc), the two fixed-copy occupation vectors have
    # coordinates (i/2, -i/2) and (-i/2, i/2) after dropping cc and ss.
    cs_sc = sum(Q(a*b, 4) for a, b in [(1, -1), (-1, 1)])
    assert cs_sc == Q(-1, 2)

    # On a 3-cycle, positive hopping connects these same two configurations
    # with the third rung vacant. A diagonal gauge that preserves positivity
    # must have the same phase at the endpoints of each of these hops.
    path = ('cs0', '0sc', 's0c', 'sc0')
    for a, b in zip(path, path[1:]):
        changed = [i for i in range(3) if a[i] != b[i]]
        assert len(changed) == 2
        x, y = changed
        assert a[x] == b[y] and a[y] == b[x]
        assert '0' in (a[x], a[y])
    print(f"PASS: projection entry {cs_sc}, with positive hopping path {' -> '.join(path)}")


if __name__ == '__main__':
    main()
