"""Exact check of equation (H), using exterior minors in a rational basis."""
from itertools import permutations, combinations
from fractions import Fraction as F
from functools import lru_cache
from random import Random
from math import comb, factorial


def block_traces(rho, p):
    # Standard module basis x_j = e_j-e_{p-1} and
    # y_t=e_{p+t}-(1/p)sum_{j<p} e_j. No orthogonality needed for traces.
    d = len(rho)
    r = d-p
    n = d-1
    # B = p^2 times the action in this basis. Start from p times the basis.
    B = [[0]*n for _ in range(n)]
    for j in range(n):
        w = [0]*d
        if j < p-1:
            w[rho[j]] = p
            w[rho[p-1]] = -p
        else:
            w[rho[j+1]] = p
            for x in range(p):
                w[rho[x]] = -1
        for i in range(p-1):
            B[i][j] = p*w[i]+sum(w[p:])
        for i in range(p,d):
            B[i-1][j] = p*w[i]

    @lru_cache(None)
    def det(I,J):
        if not I:
            return 1
        return sum((-1)**k*B[I[0]][v]*det(I[1:],J[:k]+J[k+1:])
                   for k,v in enumerate(J) if B[I[0]][v])

    blocks = {}
    for k in range(p):
        xs = list(combinations(range(p-1), k))
        for l in range(r+1):
            ys = list(combinations(range(p-1,n), l))
            blocks[k,l] = [[sum(det(I+A,I+B1) for I in xs)
                            for B1 in ys] for A in ys]
    return blocks


def formula(alpha,beta,p):
    a,b = block_traces(alpha,p),block_traces(beta,p)
    out = F(0)
    for (k,l),M in a.items():
        N = b[k,l]
        t = sum(x*N[j][i] for i,row in enumerate(M) for j,x in enumerate(row))
        out += F((-1)**(k+l)*t, comb(p-1,k)*p**(4*(k+l)))
    return out/len(alpha)


def brute(alpha,beta,p):
    d = len(alpha)
    total = 0
    for g in permutations(range(p)):
        f = g+tuple(range(p,d))
        q = [None]*d
        for i in range(d):
            q[f[i]]=alpha[f[beta[i]]]
        i,size=0,0
        while True:
            i=q[i]
            size+=1
            if i==0:
                break
        total += (size==d)
    return F(total,factorial(p))


def main():
    rng=Random(20261218)
    count=0
    for d in range(2,9):
        for r in range(min(d-2,d//2,3)+1):
            p=d-r
            for _ in range(10):
                alpha=rng.sample(range(d),d)
                # The exact identity also allows markers to map to markers.
                beta=rng.sample(range(d),d)
                v=formula(alpha,beta,p)
                b=brute(alpha,beta,p)
                if v!=b:
                    raise AssertionError((p,alpha,beta,v,b))
                count+=1
    print('PASS exact anchored conjugation formula, cases=%d, d=2..8'%count)


if __name__=='__main__':
    main()
