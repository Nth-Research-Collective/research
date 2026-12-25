"""Interval arithmetic on numpy arrays, and intervals with first derivatives in two variables.

Used by ray_bound.py and level_bound.py.  Run this file alone to test it against the ball
arithmetic of python-flint on random inputs (a few seconds):

    python intervals.py

Rounding.  Sums, products, quotients and square roots are correctly rounded by IEEE 754
hardware, so one step outward with nextafter gives a true enclosure.  The functions exp, log,
tan, cos and arccos of numpy are not correctly rounded.  We assume that their relative error is
below 1e-14 (the documented errors are a few units in the last place, below 1e-15) and widen
by 1e-14.  This assumption is the only one about floating point in the proof.
"""
import numpy as np


def up(x):
    return np.nextafter(x, np.inf)


def down(x):
    return np.nextafter(x, -np.inf)


def widened(lo, hi):
    """Enclosure from values of a library function with relative error below 1e-14."""
    return Interval(down(lo - 1e-14 * abs(lo)), up(hi + 1e-14 * abs(hi)))


class Interval:
    """An array of closed intervals [lo, hi]."""

    __slots__ = "lo", "hi"
    __array_ufunc__ = None              # a numpy array on the left must leave the operation to this class

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, float)
        self.hi = np.asarray(lo if hi is None else hi, float)

    def __add__(self, other):
        other = interval(other)
        return Interval(down(self.lo + other.lo), up(self.hi + other.hi))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __mul__(self, other):
        other = interval(other)
        products = np.stack(np.broadcast_arrays(self.lo * other.lo, self.lo * other.hi,
                                                self.hi * other.lo, self.hi * other.hi))
        return Interval(down(products.min(0)), up(products.max(0)))

    def inverse(self):
        if np.any((self.lo <= 0) & (self.hi >= 0)):
            raise ZeroDivisionError("the interval contains 0")
        return Interval(down(1 / self.hi), up(1 / self.lo))

    def __truediv__(self, other):
        return self * interval(other).inverse()

    def __rsub__(self, other):
        return interval(other) - self

    def __rtruediv__(self, other):
        return interval(other) * self.inverse()

    __radd__, __rmul__ = __add__, __mul__

    def square(self):
        a, b = abs(self.lo), abs(self.hi)
        least = np.where((self.lo <= 0) & (self.hi >= 0), 0.0, np.minimum(a, b))
        return Interval(np.maximum(down(least * least), 0), up(np.maximum(a, b) ** 2))

    def sqrt(self):
        if np.any(self.lo < 0):
            raise ValueError("square root of a negative number")
        return Interval(np.maximum(down(np.sqrt(self.lo)), 0), up(np.sqrt(self.hi)))

    def exp(self):
        return widened(np.exp(self.lo), np.exp(self.hi))

    def log(self):
        return widened(np.log(self.lo), np.log(self.hi))

    def tan(self):
        if np.any((self.lo < -1.57) | (self.hi > 1.57)):
            raise ValueError("tan is used only inside (-pi/2, pi/2)")
        return widened(np.tan(self.lo), np.tan(self.hi))

    def cos(self):
        if np.any((self.lo < 0) | (self.lo > 3.14159) | (self.hi > 3.2)):
            raise ValueError("cos is used only on intervals inside [0, 3.2] that start before pi")
        r = widened(np.cos(self.hi), np.cos(self.lo))
        past = self.hi > 3.14159                                                # the interval may contain pi
        return Interval(np.where(past, -1.0, r.lo), np.where(past, np.maximum(r.hi, up(np.cos(self.hi) + 1e-14)), r.hi))

    def arccos(self):
        """arccos of the part of the interval in [-1, 1]"""
        if np.any((self.lo < -1) | (self.lo > 1)):
            raise ValueError("arccos needs a lower end in [-1, 1]")
        return widened(np.arccos(np.minimum(self.hi, 1.0)), np.arccos(self.lo))

    def minimum(self, other):
        other = interval(other)
        return Interval(np.minimum(self.lo, other.lo), np.minimum(self.hi, other.hi))

    def maximum(self, other):
        other = interval(other)
        return Interval(np.maximum(self.lo, other.lo), np.maximum(self.hi, other.hi))

    def __getitem__(self, key):
        return Interval(self.lo[key], self.hi[key])

    @property
    def magnitude(self):
        return np.maximum(abs(self.lo), abs(self.hi))

    @property
    def centre(self):
        return (self.lo + self.hi) / 2

    @property
    def radius(self):
        """a number >= the distance from the centre to both ends"""
        return up(np.maximum(self.hi - self.centre, self.centre - self.lo))


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


PI = Interval(down(np.pi), up(np.pi))


class Jet:
    """A function of two variables on a box: enclosures of its values and of its two partial derivatives."""

    __slots__ = "value", "d1", "d2"

    def __init__(self, value, d1=0.0, d2=0.0):
        self.value, self.d1, self.d2 = interval(value), interval(d1), interval(d2)

    def __add__(self, other):
        other = jet(other)
        return Jet(self.value + other.value, self.d1 + other.d1, self.d2 + other.d2)

    def __neg__(self):
        return Jet(-self.value, -self.d1, -self.d2)

    def __sub__(self, other):
        return self + (-jet(other))

    def __mul__(self, other):
        other = jet(other)
        return Jet(self.value * other.value, self.d1 * other.value + self.value * other.d1,
                   self.d2 * other.value + self.value * other.d2)

    def __truediv__(self, other):
        other = jet(other)
        w = self.value / other.value
        return Jet(w, (self.d1 - w * other.d1) / other.value, (self.d2 - w * other.d2) / other.value)

    def __rsub__(self, other):
        return jet(other) - self

    def __rtruediv__(self, other):
        return jet(other) / self

    __radd__, __rmul__ = __add__, __mul__

    def chain(self, value, derivative):
        """g(self), from enclosures of g and g'"""
        return Jet(value, derivative * self.d1, derivative * self.d2)

    def square(self):
        return self.chain(self.value.square(), self.value * 2)

    def sqrt(self):
        r = self.value.sqrt()
        return self.chain(r, 1 / (r * 2))

    def exp(self):
        r = self.value.exp()
        return self.chain(r, r)

    def tan(self):
        r = self.value.tan()
        return self.chain(r, r.square() + 1)


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def variables(x, y):
    """The two coordinate functions on the boxes x times y."""
    return Jet(x, 1.0, 0.0), Jet(y, 0.0, 1.0)


def linear_upper_bound(f, x, y):
    """(k, s1, s2, r): on the box, f <= k + s1 (x - centre) + s2 (y - centre), and k - r is about the value at the centre."""
    at_centre = f(*variables(Interval(x.centre), Interval(y.centre)))
    on_box = f(*variables(x, y))
    s1, s2 = at_centre.d1.centre + 0 * x.lo, at_centre.d2.centre + 0 * x.lo
    r = interval((on_box.d1 - s1).magnitude) * x.radius + interval((on_box.d2 - s2).magnitude) * y.radius
    return (at_centre.value + r).hi + 0 * x.lo, s1, s2, r.hi + 0 * x.lo


def lower_bound(f, x, y):
    """A lower bound of f on the box: value at the centre minus gradient times half widths."""
    at_centre = f(*variables(Interval(x.centre), Interval(y.centre)))
    on_box = f(*variables(x, y))
    return (at_centre.value - interval(on_box.d1.magnitude) * x.radius - interval(on_box.d2.magnitude) * y.radius).lo


def quarters(boxes):
    """Splits each box (row x0, x1, y0, y1) into four.  The four parts of a box stay neighbours in the list."""
    x0, x1, y0, y1 = boxes.T
    x, y = (x0 + x1) / 2, (y0 + y1) / 2
    parts = [np.c_[a, b, c, d] for a, b in ((x0, x), (x, x1)) for c, d in ((y0, y), (y, y1))]
    return np.stack(parts, 1).reshape(-1, 4)


def grid(xs, ys):
    """All boxes [xs[i], xs[i+1]] x [ys[j], ys[j+1]]."""
    return np.array([(a, b, c, d) for a, b in zip(xs, xs[1:]) for c, d in zip(ys, ys[1:])])


def sides(boxes):
    return Interval(boxes[:, 0], boxes[:, 1]), Interval(boxes[:, 2], boxes[:, 3])


def test(n=20000):
    from flint import arb, ctx
    ctx.prec = 128
    rng = np.random.default_rng(1)
    operations = {"add": (lambda x, y: x + y, lambda x, y: x + y),
                  "multiply": (lambda x, y: x * y, lambda x, y: x * y),
                  "divide": (lambda x, y: y / x, lambda x, y: y / x),
                  "square": (lambda x, y: y.square(), lambda x, y: y * y),
                  "sqrt": (lambda x, y: x.sqrt(), lambda x, y: x.sqrt()),
                  "exp": (lambda x, y: y.exp(), lambda x, y: y.exp()),
                  "log": (lambda x, y: x.log(), lambda x, y: x.log()),
                  "tan": (lambda x, y: x.tan(), lambda x, y: x.tan()),
                  "cos": (lambda x, y: x.cos(), lambda x, y: x.cos()),
                  "arccos": (lambda x, y: (x / 2).arccos(), lambda x, y: (x / 2).acos())}

    def compare(name, ours, exact, x, y):
        px, py = (np.clip(v.lo + rng.random(n) * (v.hi - v.lo), v.lo, v.hi) for v in (x, y))
        r = ours(x, y)
        for lo, hi, a, b in zip(r.lo, r.hi, px, py):
            value = exact(arb(float(a)), arb(float(b)))
            if not arb(float(lo)) <= value <= arb(float(hi)):
                raise SystemExit(f"{name}: [{lo}, {hi}] does not contain {value} for x = {a}, y = {b}")

    for width in (0.0, 0.3):
        x, y = rng.uniform(0.01, 1.2, n), rng.uniform(-3, 3, n)
        x, y = Interval(x, x + width * rng.random(n)), Interval(y, y + width * rng.random(n))
        for name, (ours, exact) in operations.items():
            compare(name, ours, exact, x, y)
        print(f"interval width up to {width}: {len(operations)} operations, {n} random inputs each, all values enclosed")
    x = Interval(rng.uniform(3.0, 3.1415, n), rng.uniform(3.1415, 3.2, n))
    for _ in range(5):
        compare("cos", *operations["cos"], x, x)
    print(f"cos on intervals around pi: {5 * n} random inputs, all values enclosed")


if __name__ == "__main__":
    test()
