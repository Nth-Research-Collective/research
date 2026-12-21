#!/usr/bin/env python3
"""Exact finite controls for the scalar clock and the half-frequency example."""

from fractions import Fraction as Q
from math import comb


def require(ok, description):
    if not ok:
        raise AssertionError(description)


def multiply(p, q):
    coefficients = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            coefficients[i + j] += a * b
    return coefficients


def power(p, degree):
    result = [Q(1)]
    for _ in range(degree):
        result = multiply(result, p)
    return result


def mean(p):
    return sum(coefficient / (i + 1) for i, coefficient in enumerate(p))


def signed_plateaus(imbalance, corrupt=False):
    # The a=1 and a=2 imbalances cancel their first moment.
    d = (imbalance, -imbalance / 2 if not corrupt else Q(0)) + (Q(0),) * 4
    return [(sign * i, Q(1, 12) + sign * d[i - 1] / 2)
            for i in range(1, 7) for sign in (1, -1)]


def cell(scale, imbalance, corrupt=False, integrate=True):
    # Set delta=scale**8 and use one cell of length ell=scale**6.
    delta, ell, sigma = scale**8, scale**6, scale**7
    rate = scale**-4  # derivative of B divided by R
    weights = signed_plateaus(imbalance, corrupt)
    require(sum(w for _, w in weights) == 1, "plateau mass")
    require(all(w > 0 for _, w in weights), "strictly positive plateaus")
    require(ell > 24 * sigma, "positive plateau budget")
    b, t = Q(1), Q(0)
    moments = [Q(0)] * 6
    ramps = []
    for amplitude, weight in weights:
        arcs = ((0, amplitude, sigma),
                (amplitude, amplitude, (ell - 24 * sigma) * weight),
                (amplitude, 0, sigma))
        for r0, r1, h in arcs:
            # Polynomials in local time divided by the arc duration.
            r = [Q(r0), Q(r1 - r0)]
            bpath = [b, rate * h * r0, rate * h * (r1 - r0) / 2]
            if r0 != r1:
                ramps.append((t, t + h, delta * (r1 - r0) / h))
            if integrate:
                avg = [mean(power(r, 30)) + mean(power(bpath, 20))]
                for j in range(5):
                    avg.append(mean(multiply(power(r, 27 - 6*j),
                                             power(bpath, 4*j + 2))))
                for j, value in enumerate(avg):
                    moments[j] += h * value / ell
            b = sum(bpath)
            t += h
    require(t == ell, "cell time")
    ideal = [1 + sum(w * a**30 for a, w in weights)]
    ideal += [sum(w * a**(27 - 6*j) for a, w in weights) for j in range(5)]
    return b, moments, ideal, ramps


def l1_difference(first, second):
    events = {}
    for ramps, sign in ((first, 1), (second, -1)):
        for start, stop, height in ramps:
            events[start] = events.get(start, 0) + sign * height
            events[stop] = events.get(stop, 0) - sign * height
    norm, state, previous = Q(0), Q(0), Q(0)
    for time, jump in sorted(events.items()):
        norm += abs(state) * (time - previous)
        state += jump
        previous = time
    require(state == 0, "no remaining jump")
    return norm


def clock_control():
    imbalance = Q(1, 100)
    errors = []
    for scale in (Q(1, 64), Q(1, 128)):
        b, moments, ideal, _ = cell(scale, imbalance)
        require(b == 1, "exact clock return")
        errors.append([abs(x - y) for x, y in zip(moments, ideal)])
    require(all(e2 < e1 for e1, e2 in zip(*errors)), "six improving moment errors")

    scale = Q(1, 64)
    zero = cell(scale, Q(0), integrate=False)[3]
    for sign in (-1, 1):
        distances = []
        for eps in (Q(1, 1000), Q(1, 2000), Q(1, 4000)):
            ramps = cell(scale, sign * eps, integrate=False)[3]
            distances.append(l1_difference(ramps, zero))
        require(distances[0] > 0, "nontrivial imbalance control")
        require(distances[0] == 2 * distances[1] == 4 * distances[2],
                "two-sided L1 continuity at a fixed mesh")

    b_bad, _, _, _ = cell(scale, imbalance, corrupt=True, integrate=False)
    require(b_bad - 1 == scale**2 * (1 - 24 * scale) * imbalance,
            "corrupted cell drift")
    require(b_bad != 1, "negative control detects loss of clock return")

    # Exit bridge in normalized time s in [0,1]. Match terminal velocity.
    gamma, bstar, rstar = scale**2, Q(5, 4), Q(-3, 5)
    bpoly = [Q(1), Q(0), 3*(bstar - 1) - gamma*rstar,
             -2*(bstar - 1) + gamma*rstar]
    require(sum(bpoly) == bstar, "exit bridge position")
    require(sum(i * c for i, c in enumerate(bpoly)) / gamma == rstar,
            "nonzero exit velocity in terminal units")
    print("PASS exact signed cells, fixed-mesh L1 control, and nonzero exit velocity")
    print("PASS corrupted first moment fails to reset the clock")


def resonance_control():
    difference = sum(
        Q((1 - 2*((n//2) % 2)) * comb(k, (k-2*n)//2) * comb(k, (k+n)//2),
          2**(3*k))
        for k in range(0, 13, 2) for n in range(-k//2, k//2+1)
        if n and n % 2 == 0
    )
    require(difference == Q(-49452627, 17179869184), "partial mean difference")
    require(difference + 2 * Q(1, 2**12) < 0, "strict negative mean difference")
    # Dropping the phase factor amounts to choosing phases (0,0).
    wrong_phase = sum(
        Q(comb(k, (k-2*n)//2) * comb(k, (k+n)//2), 2**(3*k))
        for k in range(0, 13, 2) for n in range(-k//2, k//2+1)
        if n and n % 2 == 0
    )
    require(wrong_phase - 2 * Q(1, 2**12) > 0, "wrong phase fails strict resonance test")
    print("PASS half-frequency example with a rigorous Fourier tail bound")


if __name__ == "__main__":
    clock_control()
    resonance_control()
