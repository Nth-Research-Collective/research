"""Replay the exact correlation and stiffness arithmetic on the 3-site ring."""

from fractions import Fraction as Q


def main():
    # Use t = 1, mu = 2. Zero-flux hopping is minus the adjacency of K3
    # in each of the one-particle and one-hole sectors.
    sector_minima = (0, -2 - 2, -2 - 4, -6)
    assert tuple(n for n, e in enumerate(sector_minima) if e == min(sector_minima)) == (2, 3)

    def correlation(n, x, y):
        configs = [s for s in range(8) if s.bit_count() == n]
        transitions = 0
        for s in configs:
            if s & (1 << y):
                after_remove = s ^ (1 << y)
                transitions += not (after_remove & (1 << x))
        return Q(transitions, len(configs))

    def density(n):
        return sum(correlation(n, x, y) for x in range(3) for y in range(3)) / 9

    n0 = (density(2) + density(3)) / 2
    # The one-hole ground branch is -4 - 2*cos(epsilon) near zero.
    # The full sector stays at -6. The ground energy is their minimum.
    curvatures = (2, 0)
    thermal_stiffness = Q(sum(curvatures), len(curvatures) * 6)
    ground_stiffness = Q(min(curvatures), 6)
    assert density(2) == Q(4, 9) and density(3) == Q(1, 3)
    assert n0 == Q(7, 18) > Q(1, 3)
    assert thermal_stiffness == Q(1, 6) and ground_stiffness == 0
    print(f"PASS: n0={n0}, cooled stiffness={thermal_stiffness}, ground stiffness={ground_stiffness}")


if __name__ == "__main__":
    main()
