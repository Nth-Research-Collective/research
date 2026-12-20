#!/usr/bin/env python3
"""Local tests for the forced paths lemma in Section 'Local structure'.

The listed points are acyclic neighborhoods, with unshown boundary degrees
left open. Vertex names and color names are disjoint. We model the proxy
cut by including exactly the available points and tagging some as late.
Noncenter colors are always kept. The finite threshold is h=5.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

H = 5


def examples():
    # Names starting with '#' are color sites. Other strings are vertices.
    star = [('v', 'a%d'%i, '#a%d'%i) for i in range(H)]
    other = [('w', 'b%d'%i, '#b%d'%i) for i in range(H)]
    red = [('r%d'%i, 's%d'%i, '#R') for i in range(3)]
    blue = [('t%d'%i, 'u%d'%i, '#B') for i in range(3)]
    # The final argument specifies point indices after the early cutoff.
    yield 'one vertex', ('v',), (), star, ()
    yield 'one late degree repair', ('v',), (), star[:2], (1,)
    yield 'one color', (), ('#R',), red, ()
    yield 'one late color', (), ('#R',), red[:1], (0,)
    yield 'two colors sharing endpoint', (), ('#R','#B'), (
        red+[('r0','u0','#B')]+blue[1:]), ()
    yield 'two colors via outsider', (), ('#R','#B'), (
        red+blue+[('r0','t0','#z')]), ()
    yield 'two adjacent vertices', ('v','w'), (), (
        star[1:]+[('v','w','#z')]+other[1:]), ()
    yield 'two vertices sharing neighbor', ('v','w'), (), (
        star+[('w','a0','#b0')]+other[1:]), ()
    yield 'two vertices sharing color', ('v','w'), (), (
        star+[('w','b0','#a0')]+other[1:]), ()
    yield 'mixed direct', ('v',), ('#R',), (
        star[1:]+[('v','a0','#R')]+red[1:]), ()
    yield 'mixed via neighbor', ('v',), ('#R',), (
        star+[('a0','s0','#R')]+red[1:]), ()
    yield 'mixed via outsider', ('v',), ('#R',), (
        star+red+[('a0','r0','#z')]), ()
    yield 'mixed late color', ('v',), ('#R',), (
        star+[('v','a5','#R')]), (5,)


def boundary(points, centers):
    # Add an early noncenter point at each noncenter site, using fresh
    # leaves. This tests losses on points invisible at the path choice.
    extra = []
    for i,s in enumerate(sorted(set().union(*points)-centers)):
        x,y,c = 'X%d'%i, 'Y%d'%i, '#Z%d'%i
        extra.append((x,y,s) if s.startswith('#') else (s,y,c))
    return extra


def tree(points):
    # Every new point must join three different site components.
    parent = {s:s for p in points for s in p}
    def root(x):
        while parent[x]!=x:
            x=parent[x]
        return x
    for a,b,c in points:
        assert a!=b and c.startswith('#') and not a.startswith('#') and not b.startswith('#')
        x,y,z=map(root,(a,b,c))
        assert len({x,y,z})==3
        parent[x]=parent[y]=z
    assert len({root(x) for x in parent})==1


def path_orientations(points, chosen):
    incident=defaultdict(list)
    for i in chosen:
        a,b,c=points[i]
        incident[a].append(i)
        incident[b].append(i)
    left=set(chosen)
    paths=[]
    for start in sorted(incident):
        if len(incident[start])!=1 or incident[start][0] not in left:
            continue
        u=start
        path=[]
        while True:
            options=[i for i in incident[u] if i in left]
            if not options:
                break
            assert len(options)==1
            i=options[0]
            left.remove(i)
            a,b,c=points[i]
            path.append((i,u==b))
            u=b if u==a else a
        paths.append(path)
    assert not left
    for flips in product((0,1),repeat=len(paths)):
        yield {i:rev^flip for path,flip in zip(paths,flips) for i,rev in path}


def families(points,V,C,kept):
    # All eligible families of item 1, including ones other than the
    # greedy construction. The outsider points never participate.
    visible=[i for i,p in enumerate(points) if not (V|C).isdisjoint(p)]
    for f in range(2*len(V|C)+1):
        for chosen in combinations(visible,f):
            colors={points[i][2] for i in chosen}
            if len(colors)!=f or colors&C!=kept:
                continue
            deg=Counter(v for i in chosen for v in points[i][:2])
            if any(deg[v]!=2 for v in V) or max(deg.values(),default=0)>2:
                continue
            yield chosen


def trial(P,late,V,C,kept,n,chosen,orientation,stats):
    # Coordinate 0 is the tail, 1 the head, 2 the color.
    deleted=[set(),set(),set(C-kept)]
    for i,bit in orientation.items():
        a,b,c=P[i]
        deleted[0].add(P[i][bit])
        deleted[1].add(P[i][1-bit])
        deleted[2].add(c)
    q=n+len(C-kept)
    f=len(chosen)
    assert set(orientation)==set(chosen)
    assert [n-len(deleted[0]),n-len(deleted[1]),q-len(deleted[2])]==[n-f]*3
    assert V<=deleted[0]&deleted[1] and C<=deleted[2]
    assert f<=2*len(V|C)
    # For each surviving coordinate individually, maximize its lost
    # incidences over ALL original directions. Each point may orient
    # independently, so summing the individual attainable losses is exact.
    losses=Counter()
    for i,(a,b,c) in enumerate(P):
        if i in late:
            continue
        possible=set()
        for original in ((a,b,c),(b,a,c)):
            surviving=[(j,v) for j,v in enumerate(original) if v not in deleted[j]]
            if len(surviving)<3:
                possible.update(surviving)
        losses.update(possible)
    assert max(losses.values(),default=0)<=2
    stats['tight']+=sum(x==2 for x in losses.values())
    # Explicit original directions exactly opposite the artificial path
    # arcs. Every chosen early edge must vanish even in this extreme.
    reversed_losses=Counter()
    for i,(a,b,c) in enumerate(P):
        if i in late:
            continue
        original=(b,a,c) if orientation.get(i,1)==0 else (a,b,c)
        survives=[(j,v) for j,v in enumerate(original) if v not in deleted[j]]
        if i in orientation:
            assert original[0]!=P[i][orientation[i]] and len(survives)<3
            stats['reversed']+=1
        if len(survives)<3:
            reversed_losses.update(survives)
    assert all(k<=losses[x] for x,k in reversed_losses.items())
    stats['orientations']+=1


def main():
    totals=Counter()
    mixed=Counter()
    for name,vertices,colors,raw,after in examples():
        V,C=set(vertices),set(colors)
        centers=V|C
        points=raw+boundary(raw,centers)
        late=set(after)
        tree(points)
        for v in V:
            d=sum(v in p for i,p in enumerate(points) if i not in late)
            assert d<2*H and (len(centers)==1 or d>=H)
            assert sum(v in p for p in points)>=2
        assert all(sum(p[2]==c for i,p in enumerate(points) if i not in late)<H for c in C)
        n=max(len({x for p in points for x in p[:2]}),len({p[2] for p in points}))
        stats=Counter()
        for r in range(len(C)+1):
            for subset in combinations(sorted(C),r):
                kept=set(subset)
                choices=list(families(points,V,C,kept))
                assert choices
                # The explicit greedy proof avoids using an edge joining
                # two vertex centers. At least one such choice must exist.
                assert any(all(len(V.intersection(points[i][:2]))<2 for i in s) for s in choices)
                stats['keep choices']+=1
                for selected in choices:
                    stats['families']+=1
                    if V and C:
                        edge=next((points[i] for i in selected if points[i][2] in C),None)
                        key='discard' if edge is None else ('incident' if V.intersection(edge) else 'away')
                        mixed[key]+=1
                    for orientation in path_orientations(points,selected):
                        trial(points,late,V,C,kept,n,selected,orientation,stats)
        print('%s: keep=%d families=%d orientations=%d' %
              (name,stats['keep choices'],stats['families'],stats['orientations']))
        totals.update(stats)
    assert all(mixed[k] for k in ('discard','incident','away'))
    assert totals['tight']>0 and totals['reversed']>0
    print('mixed families discard=%d incident=%d away=%d' %
          (mixed['discard'],mixed['incident'],mixed['away']))
    print('totals keep=%d families=%d orientations=%d reversed early arcs=%d two-loss coordinates=%d' %
          (totals['keep choices'],totals['families'],totals['orientations'],
           totals['reversed'],totals['tight']))
    print('forced path checks passed')


if __name__=='__main__':
    main()
