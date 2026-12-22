"""Check the initial-endpoint and interior cases with exact fractions."""

from fractions import Fraction as Q


def functional(tau, tau_s, c):
    """Return area plus c times volume, divided by the area factor."""
    if not (0 <= tau <= tau_s):
        raise ValueError("slice outside the slab")
    return tau + c * (tau_s**2 - tau**2) / 2


def check(tau_s, c, expected):
    tau_star = min(tau_s, 1 / c)
    if tau_star != expected:
        raise AssertionError((tau_star, expected))
    for i in range(101):
        tau = tau_s * i / 100
        # This identity also proves the comparison on the full interval:
        # (tau_star - tau) * (1 - c*tau_star) >= 0 in both cases.
        gap = (tau_star - tau) * (1 - c * tau_star)
        gap += c * (tau_star - tau)**2 / 2
        actual = functional(tau_star, tau_s, c) - functional(tau, tau_s, c)
        if gap != actual or gap < 0:
            raise AssertionError((tau, gap, actual))
    print(f"PASS: tau_S={tau_s}, c={c}, maximizing tau={tau_star}")


if __name__ == "__main__":
    try:
        functional(Q(2), Q(1), Q(1, 2))
    except ValueError:
        print("NEGATIVE CONTROL: the old tau=2 is outside the slab [0, 1]")
    else:
        raise AssertionError("accepted the old infeasible maximizer")

    for c, expected in [(Q(1, 2), Q(1)), (Q(1), Q(1)), (Q(2), Q(1, 2))]:
        check(Q(1), c, expected)
