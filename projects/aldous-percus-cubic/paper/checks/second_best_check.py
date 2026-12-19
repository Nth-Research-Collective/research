"""Exact finite verification of the 3x3 second-best assignment counterexample (Remark 8)."""

import itertools


def main() -> None:
    # Matrix C in units of 10^-3 (deleting row 0 for the rectangular chart)
    C = [
        [100, 350, 350],
        [200, 150, 141],
        [300, 560, 240],
    ]
    u = [100, 200, 300]
    phi = [0, 50, 60]

    # Hole costs for leaving each column free in rows {1, 2}
    holes = []
    for h in range(3):
        cols = [j for j in range(3) if j != h]
        holes.append(min(C[1][cols[0]] + C[2][cols[1]], C[1][cols[1]] + C[2][cols[0]]))
    assert holes == [390, 440, 450], f"unexpected holes: {holes}"
    assert [h - holes[0] for h in holes] == phi

    # Row heights and cell slacks
    for i in range(3):
        assert u[i] == min(C[i][j] + phi[j] for j in range(3))
    sigma = [[C[i][j] + phi[j] - u[i] for j in range(3)] for i in range(3)]
    assert sigma == [[0, 300, 310], [0, 0, 1], [0, 310, 0]], f"unexpected sigma: {sigma}"

    # Verify spanning-tree basis: 5 tight edges connecting all 6 vertices of K_{3,3}
    tight = [(i, j) for i in range(3) for j in range(3) if sigma[i][j] == 0]
    assert tight == [(0, 0), (1, 0), (1, 1), (2, 0), (2, 2)]

    # Lexicographic permutation costs and excesses
    perms = list(itertools.permutations(range(3)))
    costs = [sum(C[i][p[i]] for i in range(3)) for p in perms]
    opt = min(costs)
    excesses = [c - opt for c in costs]
    assert opt == 490
    assert excesses == [0, 311, 300, 301, 620, 310], f"unexpected excesses: {excesses}"

    # Cheapest nonbasic chord vs second-best assignment gap
    min_chord = min(sigma[i][j] for i in range(3) for j in range(3) if sigma[i][j] > 0)
    second_best = sorted(excesses)[1]
    assert min_chord == 1
    assert second_best == 300
    print(f"3x3 counterexample PASS  opt={opt}  min_chord={min_chord}  second_best={second_best}  excesses={excesses}")


if __name__ == "__main__":
    main()
