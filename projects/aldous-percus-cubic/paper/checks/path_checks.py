#!/usr/bin/env python3
"""Deterministic tests for joining reservoirs and growing alternating forests.

Uses small combinatorial witnesses, independent of the asymptotic constants.
Python 3.8+ standard library. Costs and slacks in the cycle tests are integers.
"""
from itertools import combinations
from random import Random

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def depth_first_cycle(out, b):
    unseen = set(range(len(out)))
    stack, popped = [], []
    while len(popped) < b:
        options = unseen if not stack else unseen.intersection(out[stack[-1]])
        if options:
            new = min(options)
            unseen.remove(new)
            stack.append(new)
        else:
            popped.append(stack.pop())
    assert not any(out[v] & unseen for v in popped)
    assert len(unseen) < b
    for i in range(len(stack)-b, len(stack)):
        for j in range(b):
            if stack[j] in out[stack[i]]:
                cycle = stack[j:i+1]
                assert len(cycle) >= len(out)-4*b
                return cycle
    raise AssertionError("No closing edge")


def switch(out, cycle, h):
    """A tree of spines flowing to one root, with two entrances per spine."""
    parent = {}
    spines, entries = [], []
    for i in range(len(out)):
        a = 2*i
        first = 2*len(out) + 4*h*i
        spines.append(list(range(first, first+4*h)))
        entries.append([a, a+1])
    root = (4*h+2)*len(out)
    for i, spine in enumerate(spines):
        parent.update(zip(spine, spine[1:]+[root]))
        for v, d in zip(entries[i], (0,h-1)):
            parent[v] = spine[d]
    n = root+1
    # Tight cells and potentials give a known identity optimum.
    potentials = list(range(n))
    heights = [n+1+i for i in range(n)]
    perm = list(range(n))
    changed = set()
    slack = {}
    for t,i in enumerate(cycle):
        prev, nxt = cycle[t-1], cycle[(t+1)%len(cycle)]
        assert nxt in out[i]
        entry = entries[i][prev%2]
        exit_v = spines[i][2*h+nxt%h]
        dest = entries[nxt][i%2]
        assert dest != parent[exit_v] and potentials[dest] <= heights[exit_v]
        v, path = entry, [entry]
        while v != exit_v:
            perm[v] = parent[v]
            v = parent[v]
            path.append(v)
            assert len(path) <= 4*h
        assert h <= len(path) <= 4*h and not changed.intersection(path)
        assert set(spines[i][h:2*h]).issubset(path)
        changed.update(path)
        perm[exit_v] = dest
        slack[exit_v,dest] = 1 + (i+nxt)%13
    assert sorted(perm) == list(range(n))
    assert len(changed) >= h*len(cycle)
    v = min(changed)
    seen = set()
    while v not in seen:
        seen.add(v)
        v = perm[v]
    assert seen == changed and v == min(changed)
    def cost(i,j):
        s = 0 if i == j or parent.get(i)==j else slack.get((i,j),100)
        return heights[i]-potentials[j]+s
    assert sum(cost(i,j)-cost(i,i) for i,j in enumerate(perm)) == sum(slack.values())
    return len(changed)


def joins():
    rng=Random(9447)
    cases=moved=0
    for m in (20,21,29,30):
        b=m//10
        # Check the directed cut property exhaustively via common non-neighbors.
        for seed in range(12):
            out=[]
            for i in range(m):
                candidates=sorted(set(range(m))-{i})
                missing=rng.sample(candidates, rng.randrange(b))
                out.append(set(candidates).difference(missing))
            for i in range(seed%b):
                out[i].clear()
            assert all(len(set(A).union(*(out[i] for i in A))) > m-b
                       for A in combinations(range(m),b))
            cycle=depth_first_cycle(out,b)
            assert 2*len(cycle)>=m
            for h in (2,3,7):
                moved+=switch(out,cycle,h)
                cases+=1
    print(f"PASS  Directed cuts, DFS and single switches: {cases} cases, {moved} moved rows")


def pair(u,v):
    return min(u,v),max(u,v)


def forests():
    # All cross edges (or all edges) except a forbidden matching are cheap.
    # Synthetic h below is small enough to allow several doubling rounds.
    rng=Random(845)
    cases=augmentations=0
    for bip in (True,False):
        for m in (32,64,101):
            vertices=list(range(2*m))
            h=m//4
            for trial in range(12):
                right=list(range(m,2*m))
                rng.shuffle(right)
                forbidden={pair(i,v) for i,v in enumerate(right)}
                def allowed(i,j):
                    return i!=j and (not bip or (i<m)!=(j<m)) and pair(i,j) not in forbidden
                if not bip:
                    rng.shuffle(vertices)
                else:
                    left=list(range(m))
                    rng.shuffle(left)
                    vertices=left+right
                matching={pair(i,j) for i,j in zip(vertices[:m],vertices[m:]) if allowed(i,j)}
                matching=set(sorted(matching)[:m-1-trial*2])
                while len(matching)<m:
                    r=m-len(matching)
                    mate={k:l for e in matching for k,l in (e,e[::-1])}
                    free=sorted(set(vertices)-set(mate))
                    assert len(free)==2*r
                    ends=[free[:r],free[r:]]
                    paths={v:[v] for v in free}
                    used=set(free)
                    while len(ends[0])<h:
                        x=len(ends[0])
                        y=min(2*x,h)
                        for side in (0,1):
                            old=ends[side][:]
                            for v in vertices:
                                if len(ends[side])==y:
                                    break
                                if v in used:
                                    continue
                                u=next((i for i in old if allowed(i,v)),None)
                                if u is None:
                                    continue
                                w=mate[v]
                                assert w not in used
                                used.update((v,w))
                                paths[w]=paths[u]+[v,w]
                                ends[side].append(w)
                            assert len(ends[side])==y
                    u,v=next((i,j) for i in reversed(ends[0]) for j in reversed(ends[1])
                              if allowed(i,j))
                    path=paths[u]+paths[v][::-1]
                    assert len(set(path))==len(path)
                    assert len(path)//2 <= 1+2*((max(h,r)-1)//r).bit_length()
                    for index,(u,v) in enumerate(zip(path,path[1:])):
                        e=pair(u,v)
                        assert allowed(u,v) and (e in matching)==bool(index%2)
                        matching.symmetric_difference_update({e})
                    assert len(matching)==m-r+1
                    assert len({i for e in matching for i in e})==2*len(matching)
                    assert not matching.intersection(forbidden)
                    augmentations+=1
                cases+=1
    print(f"PASS  Disjoint alternating forests: {cases} completions, {augmentations} augmentations")


if __name__=="__main__":
    joins()
    forests()
