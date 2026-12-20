"""Additional exact identities and a growing finite overlap sum. Stdlib."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import fsum, comb, sqrt, log, exp
from lift_checks import best, brute, path_data, prime
import ham_exact as h


def triple_cover_ratio(k):
    # Uniform cubic omission counts k,k,k. Given the red labels on one side,
    # w counts blue assignments with off-diagonal row/column totals a,b,c.
    # The remaining free table entry x is the (1,2) off-diagonal count.
    D = comb(3*k,k)
    M = D*comb(2*k,k)
    C = [[comb(i,j) for j in range(i+1)] for i in range(2*k+1)]
    E = [C[k][r]*C[2*k][r] for r in range(k+1)]
    def terms():
        weight = 0
        for a,b,c in product(range(k+1),repeat=3):
            w = C[k][a]*C[k][b]*C[k][c]*sum(
                C[a][x]*C[b][a+b-c-x]*C[c][b-x]
                for x in range(max(0,b-c,a-c),min(a,b,a+b-c)+1))
            weight += w
            if w:
                yield (w*w*D**3)/(M*M*E[a]*E[b]*E[c])
        assert weight==M
    return fsum(terms())


def join_one():
    for k,u in [(1,0),(1,3),(2,2),(3,0),(5,1),(64,0),(64,7),(128,128)]:
        a = {(0,0):k,(1,1):k}
        if u:
            a[0,1] = u
        s = 2*k+u
        p = Q(4**k,s*comb(2*k,k))
        assert best(a)==p
        if s<=6:
            assert brute(a)==p
        assert prime(path_data(a)[1])==Q(4*k,s)
    print('One type pair: exact BEST vs closed form in eight cases, brute checks through s=6.')


def mean_and_fluctuations(name,edges):
    g,beta,C2,red,rel,rate2 = h.constants(edges)
    d = 2*len(edges)//g
    A = [[0]*g for _ in range(g)]
    for x,y in edges:
        A[x][y]+=1
        A[y][x]+=1
    L = [[d*(i==j)-A[i][j] for j in range(g)] for i in range(g)]
    M = [[d*(i==j)+A[i][j] for j in range(g)] for i in range(g)]
    tau = h.det([row[1:] for row in L[1:]])
    if beta:
        assert h.det(M)==0 and C2*red==Q(2*g*(d-2),d)
    else:
        assert C2*red==Q(4*(d-2)*g*tau,h.det(M))
    # Enumerate rooted nonbacktracking walks by dynamic programming.
    v = [x for edge in edges for x in edge]
    t = len(v)
    nxt = [[j for j in range(t) if v[i^1]==v[j] and j!=(i^1)] for i in range(t)]
    powers = [[int(i==j) for j in range(t)] for i in range(t)]
    series = Q()
    for ell in range(1,62):
        powers = [[sum(powers[j][a] for j in nxt[i]) for a in range(t)] for i in range(t)]
        trace = sum(powers[i][i] for i in range(t))
        if ell==1 or (ell%2 and beta):
            assert trace==0
        if ell%2:
            series += Q(2*trace,ell*(d-1)**(2*ell))
    # tr B^ell <= t (d-1)^ell. Include a floating point log tolerance.
    tail = 2*t/((d-1)**62*62*(1-1/(d-1)))
    assert abs(log(float(rel))-float(series)) < tail+5e-15
    print(f"{name:12}  C^2 det'(I-P)={C2*red}, trees={tau}, exp(variance series through 61)={exp(float(series)):.9g}")


if __name__=='__main__':
    join_one()
    goal = 32/(15*sqrt(3))
    for k in (1,2,4,16,32,64):
        z = triple_cover_ratio(k)
        if k==1: assert abs(z-27/16)<1e-12
        if k==2: assert abs(z-(428/45)/(12/5)**2)<1e-12
        print(f'triple n={3*k:3} restricted E[Y^2]/E[Y]^2={z:.9f}, limit {goal:.9f}')
    for name,base in [('K4',h.K4),('K3,3',h.K33),('bridge',h.BRIDGE),('cube',h.CUBE),
                      ('K4,4',h.K44),('K5',list(combinations(range(5),2))),
                      ('triple',h.THREE),('parallel K3',[(0,1),(1,2),(2,0)]*2)]:
        mean_and_fluctuations(name,base)
