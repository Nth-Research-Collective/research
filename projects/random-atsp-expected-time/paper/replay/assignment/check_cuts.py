"""Finite identities in the sparse-cover completion proof. Standard library only.

Uses exhaustive small permutations, integer endpoint labels and fixed-seed
Boolean graphs. No program here tests exponential asymptotic probabilities.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

counts = Counter()


def cycles(p):
    unvisited = set(range(len(p)))
    answer = []
    while unvisited:
        start = min(unvisited)
        x = start
        component = []
        while x in unvisited:
            unvisited.remove(x)
            component.append(x)
            x = p[x]
        assert x == start
        answer.append(tuple(component))
    return answer


def check_exchanges():
    for n in range(2, 8):
        for p in permutations(range(n)):
            c = cycles(p)
            counts['permutations'] += 1
            for k in range(2, len(c) + 1):
                for chosen in combinations(c, k):
                    for cuts in product(*chosen):
                        for tail in permutations(cuts[1:]):
                            order = cuts[:1] + tail
                            q = list(p)
                            for a,b in zip(order, order[1:] + order[:1]):
                                q[a] = p[b]
                            expected = {frozenset(s) for s in c if s not in chosen}
                            expected.add(frozenset().union(*chosen))
                            assert {frozenset(s) for s in cycles(q)} == expected
                            counts['distinct_color_exchanges'] += 1


def check_rotations():
    for m in range(3, 15):
        H = tuple(range(1,m))+(0,)
        for y in range(m):
            path = tuple(range(y+1, m))+tuple(range(y+1))
            def extend(path,used,remain):
                assert len(path)==m and path[0]==H[y]
                assert sorted(path)==list(range(m)) and path[-1] in used
                wmap=dict(zip(path, path[1:]))
                for u in set(path)-used:
                    assert wmap[u]==H[u]
                # Add target cycles of lengths one and three at the endpoints.
                for s in (1,3):
                    p = list(H) + list(range(m+1,m+s)) + [m]
                    q = p.copy()
                    for u in wmap:
                        q[u]=wmap[u]
                    q[m],q[path[-1]]=H[y],p[m]
                    assert len(cycles(q))==1
                    counts['absorptions']+=1
                if not remain:
                    return
                v=path[-1]
                for a in range(m//3):
                    for b in range(m-m//3,m-1):
                        z,w=path[a],path[b]
                        if z in used or w in used:
                            continue
                        # Rotate by two edges and compare with segment surgery.
                        successor = wmap.copy()
                        del successor[w]
                        successor[v] = H[z]
                        successor[z] = H[w]
                        q = path[:a+1]+path[b+1:]+path[a+1:b+1]
                        assert successor==dict(zip(q,q[1:]))
                        counts['rotations']+=1
                        extend(q,used|{w,z},remain-1)
            extend(path,{y},3)


def failed_forests():
    rng = Random(607912)
    # On fixed Boolean graphs, recover absent arcs using only the forest
    # and stalled-parent marks. Constants are rescaled at small dimensions.
    for m in (96,152):
        H = tuple(range(1,m))+(0,)
        for degree in (1,3,12,60):
            for _ in range(3):
                cheap = {(i,j) for i in range(m) for j in range(m)
                         if j!=i and H[j]!=i and rng.randrange(m)<degree}
                seen=set()
                parent={}
                stalled=set()
                for root in range(m):
                    if len(seen)>=m//6:
                        break
                    if root in seen:
                        continue
                    # An unsuccessful tree is retained. A successful one
                    # is erased for the purpose of accumulating the witness.
                    fresh={root}
                    trial={root:None}
                    initial=tuple(range(root+1,m))+tuple(range(root+1))
                    layer={root:initial}
                    even=True
                    while not (even and len(layer)>=4):
                        children={}
                        for u,path in layer.items():
                            scope = path[:m//3] if even else path[-(m//3):]
                            for w in scope:
                                if w in seen or w in fresh or (u,w) not in cheap:
                                    continue
                                fresh.add(w)
                                trial[w]=u
                                if even:
                                    children[w]=path
                                else:
                                    a=path.index(u)
                                    b=path.index(w)
                                    children[w]=path[:a+1]+path[b+1:]+path[a+1:b+1]
                                if len(children)==2*len(layer):
                                    break
                            if len(children)==2*len(layer):
                                break
                        if len(children)<2*len(layer):
                            stalled.update(layer)
                            parent.update(trial)
                            seen.update(fresh)
                            break
                        layer=children
                        even=not even
                if not seen:
                    continue
                assert 4*len(stalled)>=len(seen)
                forced=set()
                absent=set()
                for u in seen:
                    if parent[u] is not None:
                        forced.add((parent[u],u))
                for u in stalled:
                    line=[u]
                    while parent[line[-1]] is not None:
                        line.append(parent[line[-1]])
                    line.reverse()
                    y=line[0]
                    path=tuple(range(y+1,m))+tuple(range(y+1))
                    for j in range(2,len(line),2):
                        a=path.index(line[j-1])
                        b=path.index(line[j])
                        assert path[-1]==line[j-2] and a<b
                        path=path[:a+1]+path[b+1:]+path[a+1:b+1]
                    scope=path[:m//3] if len(line)%2 else path[-(m//3):]
                    for w in set(scope)-seen:
                        if H[w]!=u:
                            absent.add((u,w))
                assert forced<=cheap and not absent&cheap
                counts['forests']+=1
                counts['missing_links']+=len(absent)
                counts['tree_links']+=len(forced)
    assert counts['tree_links'] and counts['missing_links']


if __name__ == '__main__':
    check_exchanges()
    check_rotations()
    failed_forests()
    print('PASS sparse completion', ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
