"""Exact controls for the arc budget and projection perturbation."""

from fractions import Fraction as Q
from itertools import combinations


def circle(u):
    return (1-u*u)/(1+u*u), 2*u/(1+u*u)


def triple_det(a, b, c):
    x, y = (b[0]-a[0], b[1]-a[1])
    z, w = (c[0]-a[0], c[1]-a[1])
    return x*w-y*z


def main():
    # Escape margin for sqrt(.9^2+u^2) > .45+.7*u.
    a = 1-Q(7, 10)**2
    b = -2*Q(9, 20)*Q(7, 10)
    c = Q(9, 10)**2-Q(9, 20)**2
    assert c-b*b/(4*a) == Q(351, 850) > 0
    assert Q(9, 20)-Q(1, 10) > Q(1, 3)
    assert 128*Q(3, 4)**2-3 == 69
    assert Q(9, 256) < Q(1, 4)
    # The integrated virial comparison uses the extra -1 in kinetic energy.
    for U in (Q(1), Q(5, 2), Q(20)):
        for phi in (Q(2), Q(7, 2), Q(20)):
            assert (2*U-4)*phi-2*(phi-2)*(U-1) == 4*(U-1-phi/2)

    for mu in (Q(1, 3), Q(1, 4), Q(1, 50)):
        H = 256/mu**2
        B = 2**18*H**6
        assert 128*H**6/B <= Q(1, 256)
        assert 6*H/B < Q(1, 32)  # Bounds sqrt(3)*(2H+H)/B for each outer distance.
    assert Q(2, 256)*Q(4, 3)**7 < Q(1, 3)
    assert Q(2*7, 256)*Q(4, 3)**6 < 1
    assert 2*2*2 < 3*3  # Exact inequality for charging 2*sqrt(2) < 3.

    directions = [circle(Q(n, d)) for n, d in ((0,1), (1,7), (2,7), (1,2), (-3,2))]
    directions.append((Q(-1), Q(0)))
    assert all(x*x+y*y == 1 for x, y in directions)
    assert all(triple_det(*t) != 0 for t in combinations(directions, 3))
    assert triple_det(directions[0], directions[1], directions[0]) == 0
    # Coincident projected arcs have an entire diagonal of equal values.
    # Their identical tangents exclude those values from the transverse fiber.
    for t in (Q(0), Q(1, 4), Q(1)):
        p, q = (t, t*t), (t, t*t)
        da, db = (1, 2*t), (1, 2*t)
        assert p == q and da[0]*db[1]-da[1]*db[0] == 0

    print('PASS: escape, integrated virial, analytic arc and arc cost inequalities')
    print('PASS: distinct triples pass the projection rank test. Repeated times fail.')
    print('PASS: coincident arcs fail the transverse determinant test')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
