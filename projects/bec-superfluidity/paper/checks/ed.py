"""Small exact-diagonalisation toolkit, Python standard library only.

eigh        eigenvalues and eigenvectors of a real symmetric matrix (Householder + implicit QL)
System      lattice bosons on a finite graph in the grand canonical ensemble, number sector by number sector
"""
import math
from itertools import combinations, product
from operator import mul


def dot(u, v):
    return sum(map(mul, u, v))


def eigh(a):
    """Return (w, v): a v[k] = w[k] v[k]; v[k] is the k-th normalised eigenvector (as a list)."""
    n = len(a)
    if n == 1:
        return [a[0][0]], [[1.0]]
    a = [list(map(float, r)) for r in a]
    d, e = [0.0] * n, [0.0] * n
    # Householder reduction to tridiagonal form; the reflectors are kept in 'hs'
    hs = []
    for k in range(n - 2):
        x = [a[i][k] for i in range(k + 1, n)]
        s = math.sqrt(dot(x, x))
        if s < 1e-300:
            hs.append(None)
            e[k + 1] = 0.0
            continue
        al = -math.copysign(s, x[0])
        x[0] -= al
        nr = dot(x, x)
        if nr < 1e-300:
            hs.append(None)
            e[k + 1] = al
            continue
        sub = [a[i][k + 1:] for i in range(k + 1, n)]
        p = [2.0 / nr * dot(r, x) for r in sub]
        c = dot(x, p) / nr
        q = [pi - c * xi for pi, xi in zip(p, x)]
        for i in range(k + 1, n):
            xi, qi = x[i - k - 1], q[i - k - 1]
            a[i][k + 1:] = [s0 - xi * qj - qi * xj for s0, qj, xj in zip(sub[i - k - 1], q, x)]
        e[k + 1] = al
        hs.append((x, nr))
    for i in range(n):
        d[i] = a[i][i]
    e[n - 1] = a[n - 1][n - 2]
    # accumulate the transformation: rows of z are the columns of Q
    z = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for k in range(n - 3, -1, -1):
        if hs[k] is None:
            continue
        x, nr = hs[k]
        for r in z[k + 1:]:
            c = 2.0 / nr * dot(r[k + 1:], x)
            if c:
                r[k + 1:] = [ri - c * xi for ri, xi in zip(r[k + 1:], x)]
    # implicit QL on (d, e); z[k] becomes the k-th eigenvector
    e = e[1:] + [0.0]
    for l in range(n):
        it = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-17 * dd or e[m] == 0.0:
                    break
                m += 1
            if m == l:
                break
            it += 1
            if it > 200:
                raise RuntimeError("QL does not converge")
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            i = m - 1
            while i >= l:
                f, b = s * e[i], c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s, c = f / r, g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
                zi, zj = z[i], z[i + 1]
                z[i + 1] = [s * u + c * v for u, v in zip(zi, zj)]
                z[i] = [c * u - s * v for u, v in zip(zi, zj)]
                i -= 1
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return d, z


def compositions(n, k, cap):
    """All occupation tuples of k sites with sum n and entries at most cap."""
    if k == 1:
        if n <= cap:
            yield (n,)
        return
    for a in range(min(n, cap), -1, -1):
        for r in compositions(n - a, k - 1, cap):
            yield (a,) + r


class System:
    """H = - sum_{x<y} t_xy (b+_x b_y + h.c.) + sum_x [ V_x n_x + U/2 n_x (n_x - 1) ].

    U = None means hard core. For soft bosons the sectors 0..nmax are kept.
    """

    def __init__(self, nsite, bonds, V, U=None, nmax=None):
        self.n, self.bonds, self.V, self.U = nsite, bonds, V, U
        cap = 1 if U is None else nmax
        self.secs = []
        for N in range((nsite if U is None else nmax) + 1):
            st = list(compositions(N, nsite, cap))
            ix = {s: i for i, s in enumerate(st)}
            h = [[0.0] * len(st) for _ in st]
            for i, s in enumerate(st):
                h[i][i] = sum(v * a for v, a in zip(V, s)) + (0.0 if U is None else U / 2 * sum(a * (a - 1) for a in s))
            for (x, y), t in bonds.items():
                for i, j, v in self.hop(st, ix, x, y, cap):
                    h[i][j] -= t * v
                    h[j][i] -= t * v
            w, z = eigh(h)
            self.secs.append((N, st, ix, w, z))
        self.cap = cap

    @staticmethod
    def hop(st, ix, x, y, cap):
        """Matrix elements (i, j, value) of b+_x b_y, x != y."""
        out = []
        for j, s in enumerate(st):
            if s[y] and s[x] < cap:
                r = list(s)
                r[y] -= 1
                r[x] += 1
                i = ix.get(tuple(r))
                if i is not None:
                    out.append((i, j, math.sqrt(s[y] * r[x])))
        return out

    def thermal(self, beta, mu=0.0):
        """Weights of all eigenstates, normalised; returns list per sector and log Z offset."""
        e0 = min(min(w) - mu * N for N, _, _, w, _ in self.secs)
        raw = [[math.exp(-beta * (e - mu * N - e0)) for e in w] for N, _, _, w, _ in self.secs]
        Z = sum(map(sum, raw))
        return [[p / Z for p in r] for r in raw]

    def one_body(self, wt):
        """G[x][y] = <b+_x b_y>, GN[x][y] = <b+_x b_y N>, n2[x] = <n_x^2>, D[x][y][u] = <b+_x b_y n_u>."""
        n = self.n
        G = [[0.0] * n for _ in range(n)]
        GN = [[0.0] * n for _ in range(n)]
        D = [[[0.0] * n for _ in range(n)] for _ in range(n)]
        n2 = [0.0] * n
        for (N, st, ix, w, z), p in zip(self.secs, wt):
            cols = list(zip(*z))                      # cols[i][k] = component i of eigenvector k
            for i, s in enumerate(st):
                r = sum(pk * c * c for pk, c in zip(p, cols[i]))
                for x in range(n):
                    if s[x]:
                        G[x][x] += r * s[x]
                        GN[x][x] += r * s[x] * N
                        n2[x] += r * s[x] ** 2
                        for u in range(n):
                            D[x][x][u] += r * s[x] * s[u]
            wcols = [[pk * c for pk, c in zip(p, ci)] for ci in cols]
            for x in range(n):
                for y in range(x + 1, n):
                    for i, j, v in self.hop(st, ix, x, y, self.cap):
                        r = v * dot(wcols[i], cols[j])
                        G[x][y] += r
                        GN[x][y] += r * N
                        for u in range(n):
                            if u != x and u != y:
                                D[x][y][u] += r * st[j][u]
        for x in range(n):
            for y in range(x):
                G[x][y], GN[x][y], D[x][y] = G[y][x], GN[y][x], D[y][x]
        return G, GN, n2, D

    def rho(self, wt):
        """Density matrices of all number sectors in the occupation basis."""
        out = []
        for (N, st, ix, w, z), p in zip(self.secs, wt):
            cols = list(zip(*z))
            wc = [[pk * c for pk, c in zip(p, ci)] for ci in cols]
            out.append([[dot(a, b) for b in cols] for a in wc])
        return out

    def word(self, rho, ops):
        """<O_1 O_2 ... O_m>, ops = [(site, +1 for b+ / -1 for b), ...], number conserving.

        The word maps an occupation state to a multiple of one occupation state, also if intermediate states leave the
        range of N that is kept, so no error arises from the operators."""
        tot = 0.0
        for (N, st, ix, w, z), r in zip(self.secs, rho):
            for j, s in enumerate(st):
                v, q = 1.0, list(s)
                for x, sg in reversed(ops):
                    if sg > 0:
                        if self.U is None and q[x] == 1:
                            v = 0.0
                            break
                        q[x] += 1
                        v *= q[x]
                    else:
                        if q[x] == 0:
                            v = 0.0
                            break
                        v *= q[x]
                        q[x] -= 1
                if v:
                    tot += math.sqrt(v) * r[j][ix[tuple(q)]]
        return tot

    def cost(self, rho, beta_u, x, y):
        """<<(1/4) {B, {B, K_xy}}>> in two copies, B = sum_u beta_u m_u, m_u = b+_1u b_2u + b+_2u b_1u, K_xy = b+_1x b_1y + b+_2x b_2y."""
        P, M = 1, -1
        tot = 0.0
        for u, bu in enumerate(beta_u):
            for v, bv in enumerate(beta_u):
                if bu * bv == 0.0:
                    continue
                g1 = self.word(rho, [(u, M), (v, P)])      # <b_u b+_v>
                g2 = self.word(rho, [(u, P), (v, M)])      # <b+_u b_v>
                k = [(x, P), (y, M)]
                a = self.word(rho, [(u, P), (v, M)] + k) * g1 + self.word(rho, [(u, M), (v, P)] + k) * g2
                b = self.word(rho, [(u, P)] + k + [(v, M)]) * g1 + self.word(rho, [(u, M)] + k + [(v, P)]) * g2
                c = self.word(rho, k + [(u, P), (v, M)]) * g1 + self.word(rho, k + [(u, M), (v, P)]) * g2
                tot += bu * bv * 0.25 * 2 * (a + 2 * b + c)
        return tot

    def current_squares(self, A):
        """Squares of the matrix elements of the real antisymmetric matrix sum_{x<y} t A_xy (b+_x b_y - h.c.) in the eigenbasis."""
        out = []
        for N, st, ix, w, z in self.secs:
            m = len(st)
            rows = [[] for _ in range(m)]
            for (x, y), a in A.items():
                t = self.bonds.get((x, y), self.bonds.get((y, x)))
                for i, j, v in self.hop(st, ix, x, y, self.cap):
                    rows[i].append((j, t * a * v))
                    rows[j].append((i, -t * a * v))
            jz = [[sum(v * zk[j] for j, v in r) for r in rows] for zk in z]
            out.append([[dot(zk, jk) ** 2 for zk in z] for jk in jz])
        return out

    def stiffness(self, A, G, wt, beta, mu, sq=None):
        """Second derivative of the free energy: sum over ordered pairs t A^2 G - beta (J_A, J_A)."""
        sq = sq or self.current_squares(A)
        dia = sum(2 * self.bonds.get((x, y), self.bonds.get((y, x))) * a * a * G[x][y] for (x, y), a in A.items())
        duh = 0.0
        for (N, st, ix, w, z), p, s2 in zip(self.secs, wt, sq):
            for k in range(len(w)):
                wk, pk, r = w[k], p[k], s2[k]
                for l in range(len(w)):
                    if r[l]:
                        de = beta * (w[l] - wk)
                        duh += r[l] * (pk if abs(de) < 1e-9 else (pk - p[l]) / de)
        return dia - beta * duh


def torus(dims, t):
    """Nearest-neighbour bonds of a torus; returns sites, index map, bonds {(x, y): t}; sides must be >= 3 (or 1)."""
    sites = list(product(*[range(L) for L in dims]))
    ix = {s: i for i, s in enumerate(sites)}
    bonds = {}
    for s in sites:
        for a, L in enumerate(dims):
            if L == 1:
                continue
            r = list(s)
            r[a] = (r[a] + 1) % L
            x, y = ix[tuple(r)], ix[s]
            if (y, x) in bonds:                       # side 2: a single bond
                continue
            bonds[(x, y)] = t
    return sites, ix, bonds


if __name__ == "__main__":
    import random
    random.seed(1)
    for n in (2, 5, 30):
        a = [[0.0] * n for _ in range(n)]
        for i, j in list(combinations(range(n), 2)) + [(i, i) for i in range(n)]:
            a[i][j] = a[j][i] = random.gauss(0, 1)
        w, z = eigh(a)
        res = max(abs(dot(a[i], z[k]) - w[k] * z[k][i]) for i in range(n) for k in range(n))
        ort = max(abs(dot(z[i], z[j]) - (i == j)) for i in range(n) for j in range(n))
        print(n, "residual %.1e  orthogonality %.1e" % (res, ort))
