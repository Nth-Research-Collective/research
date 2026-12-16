"""Check the inverse-cube concentration primitive and its sign convention."""

import sympy as s


def main():
    w, z, A, d = s.symbols('w z A d', real=True)
    # A=atan(w/z); d is the added acceleration in the log-radius clock.
    norm2 = w*w+z*z
    F = w*z/2 + (norm2/2-1)*A
    Fw = s.diff(F, w) + s.diff(F, A)*z/norm2
    Fz = s.diff(F, z) - s.diff(F, A)*w/norm2
    assert s.cancel(Fw - (z-z/norm2+w*A)) == 0
    assert s.cancel(Fz - (w/norm2+z*A)) == 0

    y = s.symbols('y', real=True)  # 2 sinh(x/2)
    along = Fw*(-y*z/2+d) + Fz*y*w/2
    assert s.cancel(along + y*(z*z-1)/2 - d*Fw) == 0

    # Set r=ell*v^2, so z=v+1/v and y=v-1/v.
    v, H, ell, Delta = s.symbols('v H ell Delta', positive=True)
    r = ell*v*v
    clock = H/(ell*v**3)
    drift = (-y*(z*z-1)/2).subs({y:v-1/v, z:v+1/v})
    assert s.cancel(2*clock*drift/(H*ell**2)-(r**-3-ell**-3)) == 0
    assert s.cancel(2*clock/(H*ell**2)*Delta/(2*H*H*ell*r)
                    - Delta/(H**2*ell**5*v**5)) == 0
    control = 2*clock*drift/(H*ell**2)+(r**-3-ell**-3)
    assert control.subs({ell:1, v:2}) == -s.Rational(63, 32)

    # Negative control: zero mean sinh(x) alone is not sufficient.
    u, b = s.Rational(1, 4), s.Rational(4)
    assert 4*(u*u-u**-2)+17*(b-b**-1) == 0
    assert 4*(u**3-u**-3)+17*(s.sqrt(b)**3-s.sqrt(b)**-3) < 0
    print('PASS: exact log-radius derivative, physical scales and reversed-sign control')
    print('PASS: zero first signed moment does not imply the cubic comparison')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
