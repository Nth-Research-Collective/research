#!/usr/bin/env python3
"""Finite exact checks for Small-time local controllability is not semialgebraic.

Python 3.9+, standard library only. No ODE simulation or floating-point tests.
The convergence, compactness, perturbation and fixed point arguments are proofs
in the accompanying paper. No claim of verifying the cited HGAS theorem.
"""
from fractions import Fraction as Q
from math import comb, gcd
from itertools import chain


def require(condition):
    if not condition:
        raise ArithmeticError("failed exact identity")


class Polynomial(dict):
    """Sparse polynomial over Q. A monomial is a sorted tuple of symbol names."""

    def __init__(self, arg=0):
        if isinstance(arg, dict):
            super().__init__((mon, Q(v)) for mon, v in arg.items() if v)
        elif isinstance(arg, str):
            super().__init__({(arg,): Q(1)})
        else:
            super().__init__({(): Q(arg)} if arg else {})

    def __add__(self, other):
        out = dict(self)
        for m, c in Polynomial(other).items():
            out[m] = out.get(m, 0) + c
        return Polynomial(out)

    __radd__ = __add__

    def __mul__(self, other):
        out = {}
        for m, c in self.items():
            for k, a in Polynomial(other).items():
                key = tuple(sorted(m + k))
                out[key] = out.get(key, 0) + c*a
        return Polynomial(out)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __pow__(self, n):
        v = Polynomial(1)
        for _ in range(n):
            v *= self
        return v

    def diff(self, name):
        out = {}
        for m, c in self.items():
            if name in m:
                k = m.index(name)
                out[m[:k]+m[k+1:]] = c*m.count(name)
        return Polynomial(out)

    def sub(self, name, value):
        out = Polynomial()
        for m, c in self.items():
            out += Polynomial({tuple(i for i in m if i != name): c*value**m.count(name)})
        return out

    def weights(self, weights):
        return {sum(weights.get(i, 0) for i in m) for m in self}


def symbols(names):
    return list(map(Polynomial, names.split()))


def moment_test():
    nodes = list(range(1, 7))
    degrees = [1]+[27-6*j for j in range(5)]
    matrix = [[Q(x**k) for x in nodes] for k in degrees]
    a = [row+[Q(i == j) for j in range(6)] for i, row in enumerate(matrix)]
    det = Q(1)
    for i in range(6):
        pivot = next(j for j in range(i, 6) if a[j][i])
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            det *= -1
        f = a[i][i]
        det *= f
        a[i] = [x/f for x in a[i]]
        for j in range(6):
            if j != i:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    require(det != 0)
    S = 1 + Q(sum(x**30 for x in nodes), 6)
    # Verify constant profile and a basis of the affine weight map.
    for j in range(6):
        d = [row[6+j]*S if j else Q(0) for row in a]
        eta = Q(1, 12)/(1+max(map(abs, d)))
        law = [(s*x, Q(1,12)+s*eta*y/2) for x,y in zip(nodes,d) for s in (-1,1)]
        require(all(w > 0 for x,w in law))
        avg = lambda k: sum(w*x**k for x,w in law)
        require(avg(0) == 1 and avg(1) == 0 and 1+avg(30) == S)
        require(all(avg(k) == (eta*S if i == j else 0)
                    for i,k in enumerate(degrees) if i))
    print("PASS  signed moment map, det =", det, "clock mean =", S)


def angular_and_scaling():
    a,b,c,d,omega,beta,lam = symbols("y0 y1 y2 y3 omega beta lam")
    y = [a,b,c,d]
    l = a*a+b*b
    r = c*c+d*d
    q, diff = l+r, l-r
    D = q-a*c
    L, R = D-beta*q-diff, D-beta*q+diff
    F = [L*a-D*b, L*b+D*a, R*c-omega*D*d, R*d+omega*D*c]
    # Polynomial numerators of derivatives along F. Divide by q for G.
    dl = 2*(a*F[0]+b*F[1])
    dr = 2*(c*F[2]+d*F[3])
    require(dl+dr == 2*((D-beta*q)*q-diff**2))
    require((dl-dr)*q-diff*(dl+dr) == -2*diff*(q*q-diff**2))
    require(a*F[1]-b*F[0] == D*l)
    require(c*F[3]-d*F[2] == omega*D*r)
    require(q*q-diff**2 == 4*l*r)
    x,p,A,R0,B0 = symbols("x p A r b")
    h = symbols("h0 h1 h2 h3")
    H = R0**30+B0**20
    cost = H*(sum((x*q*u-f)**2 for u,f in zip(h,F))-lam**2*q**3)
    multi = sum((x**4*q*u-x**2*f+p**2*q*v)**2
                for u,f,v in zip(h,F,y))-A**2*x**4*q**3
    W = {"r":1, "b":Q(3,2), "x":30,
         **{"h%d"%j:30 for j in range(4)}, **{"y%d"%j:60 for j in range(4)}}
    require([H.weights(W),cost.weights(W)] == [{30},{390}])
    require(all((R0**(27-6*j)*B0**(4*j+2)).weights(W)=={30} for j in range(5)))
    deg = {k:1 for k in chain(W, ["A","p"])}
    require(max(cost.weights(deg)) == 38 and max(multi.weights(deg)) == 14)
    require((Q(1,39)*R0**39).diff("r")==R0**38)
    # Active flight: y=alpha W, h=alpha W'/xi^2, x=xi, p=xi k.
    weight_a = {f"{s}{j}":1 for s in "yh" for j in range(4)}
    weight_x = {"x":1,"p":1, **{"h%d"%j:-2 for j in range(4)}}
    require(multi.weights(weight_a)=={6} and multi.weights(weight_x)=={4})
    print("PASS  cubic flow, angular identities, degree 38 and 14, dilation exponents")


def algebra():
    a,b,c,d,t = symbols("a b c d t")
    curve = a*(1-3*t**2+2*t**3)+b*(t-2*t**2+t**3)+c*(3*t**2-2*t**3)+d*(t**3-t**2)
    for point,value,derivative in [(0,a,b),(1,c,d)]:
        require(curve.sub("t",point)==value and curve.diff("t").sub("t",point)==derivative)
    k,L,E,y,x,lam,K = symbols("k L E y x lam K")
    # Exact completions of squares after applying the gradient bound.
    rhs = E**2-k*L*y**3*E+(k-k*lam*K-lam**2)*y**6
    lower = Q(1,2)*E**2+(k-k*lam*K-lam**2-Q(1,2)*k**2*L**2)*y**6
    require(rhs-lower==Q(1,2)*(E-k*L*y**3)**2)
    rhs = E**2-k*L*x**2*y**3*E+(k-6*k*K*x-a**2)*x**4*y**6
    lower = Q(1,2)*E**2+(k-6*k*K*x-a**2-Q(1,2)*k**2*L**2)*x**4*y**6
    require(rhs-lower==Q(1,2)*(E-k*L*x**2*y**3)**2)
    require(Q(7,8)-Q(3,4)==1-Q(7,8)==Q(1,8))
    require(Q(3,4)-Q(1,2)==Q(3,2)-Q(1,4)-1==Q(1,4))
    require(Q(3,2)-2*Q(1,4)==1)
    print("PASS  cubic joins, Young inequalities and ramp exponents")


def resonance(p,q):
    """Valid for every coprime 0 < p < q. Return one positive summand."""
    require(0<p<q and gcd(p,q)==1)
    k = 2*q
    require(2*p-2*q*Q(p,q)==0)
    # Product of two cosine powers, and the extra factor 2^(-k).
    coeff = Q(comb(k,q+p)*comb(k,0),2**(3*k))
    require(coeff>0)
    return coeff


if __name__ == "__main__":
    moment_test()
    angular_and_scaling()
    algebra()
    for q in range(2,65):
        for p in range(1,q):
            if gcd(p,q)==1:
                resonance(p,q)
    print("PASS  resonance formula evaluated for all reduced denominators 2 through 64")
