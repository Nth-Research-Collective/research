"""Check the last column in a direct switch from a moved row."""
from itertools import permutations


def check(m):
    # Index columns by their holders in the original optimum.
    count = 0
    for sigma in permutations(range(m)):
        fixed = [i for i in range(m) if sigma[i] == i]
        for v in range(m):
            if sigma[v] == v:
                continue
            for length in range(1, len(fixed) + 1):
                for path in permutations(fixed, length):
                    rows = (v,) + path
                    successor = dict(zip(rows, path + (v,)))
                    expected = [sigma[successor.get(i, i)] for i in range(m)]
                    actual = list(sigma)
                    for i, j in zip(rows, path):
                        actual[i] = j
                    actual[path[-1]] = sigma[v]
                    if actual != expected or len(set(actual)) != m:
                        raise AssertionError((sigma, rows, actual))
                    # Negative control: return the original column instead.
                    actual[path[-1]] = v
                    if len(set(actual)) != m - 1 or sigma[v] in actual:
                        raise AssertionError(('control', sigma, rows, actual))
                    count += 1
    return count


if __name__ == '__main__':
    total = sum(check(m) for m in range(3, 7))
    print(f'{total} direct switches: current column works, original column fails')
