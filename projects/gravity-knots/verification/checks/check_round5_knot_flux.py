#!/usr/bin/env python3
"""Independent integer diagram check and rational lower-flux controls."""

import argparse
from bisect import bisect_left
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def sub(a, b):
    return tuple(x-y for x,y in zip(a,b))


def diagram(points, project):
    pts = list(map(project, points))
    n = len(pts)
    edges = list(zip(pts, pts[1:]+pts[:1]))
    dx = [sub(b,a) for a,b in edges]
    assert all(cross(dx[i-1],dx[i]) for i in range(n))
    origin = min(p[0] for p in pts)
    width = max(1, (max(p[0] for p in pts)-origin)//96)
    bins = {}
    left = []
    for i,(a,b) in enumerate(edges):
        low, high = (min(a[0],b[0])-origin)//width, (max(a[0],b[0])-origin)//width
        left.append(low)
        for bucket in range(low,high+1):
            bins.setdefault(bucket,[]).append(i)
    cuts = []
    seen = set()
    for bucket, ids in bins.items():
        for k,i in enumerate(ids):
            a,b = edges[i]
            u = dx[i]
            for j in ids[k+1:]:
                if bucket != max(left[i],left[j]) or j-i in (1,n-1):
                    continue
                c,d = edges[j]
                if any(max(a[k],b[k]) < min(c[k],d[k]) or max(c[k],d[k]) < min(a[k],b[k]) for k in (0,1)):
                    continue
                v = dx[j]
                p,q = cross(u,sub(c,a)),cross(u,sub(d,a))
                r,s = cross(v,sub(a,c)),cross(v,sub(b,c))
                if p*q > 0 or r*s > 0:
                    continue
                assert p*q < 0 and r*s < 0, (i,j,"degenerate view")
                t = Q(r,r-s)
                w = Q(p,p-q)
                at, bt = i+t,j+w
                lift = a[2]+t*u[2]-c[2]-w*v[2]
                assert lift and at not in seen and bt not in seen
                seen.update((at,bt))
                cuts.append((bt,at) if lift > 0 else (at,bt))
    return sorted(cuts)


def nullity(cuts):
    ends = [u for u,_ in cuts]
    n = len(cuts)
    rows = [[0]*n for _ in range(n)]
    for i, (_,over) in enumerate(cuts):
        rows[i][i] += 1
        rows[i][(i+1)%n] += 1
        rows[i][bisect_left(ends,over)%n] -= 2
    rank = 0
    for j in range(n):
        pivot = next((i for i in range(rank,n) if rows[i][j]%3), None)
        if pivot is None:
            continue
        rows[rank],rows[pivot] = rows[pivot],rows[rank]
        for i in range(rank+1,n):
            factor = rows[i][j]*rows[rank][j] % 3
            rows[i] = [(x-factor*y)%3 for x,y in zip(rows[i],rows[rank])]
        rank += 1
    return n-rank


def points(path, sha):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == sha
    return [tuple(map(int,row.split()[:3])) for row in raw.splitlines()]


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("archive", type=Path)
    args = cli.parse_args()
    path = points(args.archive / "path.txt", "13364236e32d3026e0de7c3751721fb0c3b4ef2f762dde5ec894501d0e4f0743")
    single = points(args.archive / "single.txt", "f558fe761b609b169b1ea33b16b51b6782fcac406d3f0d5a505bdf81be19c3a1")
    apex = tuple(a+b for a,b in zip((-771051160,-468477940,619960330),(-418228860,5707522930,-6152198220)))
    generic = lambda p: (11*p[0]+2*p[1]+p[2],13*p[1]-3*p[2],p[2])
    for name, seq in (('body 1 ball cap',path[401:3142]+[apex]),('body 1 full chord',path[:3910])):
        crossings = diagram(seq,generic)
        dim = nullity(crossings)
        assert dim >= 2
        # Flip one crossing in the same planar diagram, keeping it generic.
        flips = [i for i in range(len(crossings))
                 if nullity(sorted(crossings[:i]+[crossings[i][::-1]]+crossings[i+1:])) == 1]
        assert flips
        print(name, len(crossings), 'crossings, Fox nullity',dim,'height mutation at index',flips[0])
    crossings = diagram(single[:3910],lambda p:(p[0],p[2],-p[1]))
    assert len(crossings) == 1 and nullity(crossings) == 1
    print('body 3 full chord: one crossing, edges',*[int(t) for t in crossings[0]])

    # Independent coarea factors: 4H/9 times k/3 times a3/|a|^3.
    lower_jac = Q(4,27)*Q(3,2)*Q(3,4)/Q(21,20)**3
    assert lower_jac > Q(1,100)
    # Removing the polar area factor would lose dependence on the angular width.
    assert lower_jac == Q(4000,27783)  # Pins the strict lower-bound arithmetic.
    assert Q(1,4)*Q(1,100) == Q(1,400)
    print('Coarea lower density:',lower_jac,'> 1/100; energy-wall width contributes 1/(4M)')


if __name__ == '__main__':
    main()
