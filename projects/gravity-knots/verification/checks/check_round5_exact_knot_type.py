#!/usr/bin/env python3
"""Bounded exact Reidemeister search on the two Round 5 polygon diagrams."""

from collections import deque
from pathlib import Path
import sys

from check_round5_knot_flux import cross, diagram, points, sub


def code(poly):
    project = lambda p: (37*p[0]+p[2],101*p[1]+p[2],p[2])
    crossings = diagram(poly,project)
    pp = list(map(project,poly))
    tangents = [sub(pp[(i+1)%len(pp)],a) for i,a in enumerate(pp)]
    visits = []
    for k,(under,over) in enumerate(crossings):
        sign = 1 if cross(tangents[int(over)],tangents[int(under)]) > 0 else -1
        visits.extend([(under,(k,0,sign)),(over,(k,1,sign))])
    return tuple(v for _,v in sorted(visits))


def other(d,n):
    i,k = divmod(d,2)  # incoming, outgoing
    return 2*((i+1)%n) if k else 2*((i-1)%n)+1


def faces(word):
    n = len(word)
    visits = {(k,o):i for i,(k,o,_) in enumerate(word)}
    rot = {}
    for k,o,sign in word:
        if not o:
            continue
        a,b = 2*visits[k,1],2*visits[k,0]
        turn = (a+1,b+1,a,b) if sign == 1 else (a+1,b,a,b+1)
        rot.update(zip(turn,turn[1:]+turn[:1]))
    unseen = set(rot)
    result = []
    while unseen:
        d = start = min(unseen)
        row = []
        while d in unseen:
            unseen.remove(d)
            row.append(d)
            d = rot[other(d,n)]
        assert d == start
        result.append(tuple(row))
    assert len(result) == n//2+2, 'not a sphere diagram'
    return result


def moves(word):
    n=len(word)
    for face in faces(word):
        k=len(face)
        if k not in (1,2):
            continue
        edges=[(h//2,other(h,n)//2) for h in face]
        ids={word[a][0] for a,_ in edges}
        if len(ids)!=k:
            continue
        if k==1:
            yield (k,face),tuple(w for w in word if w[0] not in ids)
        else:
            kinds=sorted(word[a][1]+word[b][1] for a,b in edges)
            if k==2 and kinds==[0,2]:
                assert sum(word[a][2] for a,_ in edges)==0
                yield (k,face),tuple(w for w in word if w[0] not in ids)


def canonical(word):
    def reindex(w):
        seen={}
        return tuple((seen.setdefault(k,len(seen)),o,sign) for k,o,sign in w)
    return min((reindex(word[i:]+word[:i]) for i in range(len(word))),default=())


def trefoil(word):
    return (len(word)==6 and len({g[2] for g in word})==1
            and all(word[i][0]==word[i+3][0] for i in range(3))
            and all(word[i-1][1]!=word[i][1] for i in range(6)))


def find(start,limit=5000):
    queue=deque([(start,[])])
    seen={canonical(start)}
    while queue:
        word,path=queue.popleft()
        if trefoil(word):
            return path,word,len(seen)
        for move,w in moves(word):
            key=canonical(w)
            if key not in seen and len(seen)<limit:
                seen.add(key)
                queue.append((w,path+[move]))
    raise RuntimeError(f"No trefoil reduction within {len(seen)} exact states")


def main():
    root=Path(sys.argv[1])
    path=points(root/'path.txt','13364236e32d3026e0de7c3751721fb0c3b4ef2f762dde5ec894501d0e4f0743')
    apex=tuple(a+b for a,b in zip((-771051160,-468477940,619960330),(-418228860,5707522930,-6152198220)))
    for name,poly in [('ball cap',path[401:3142]+[apex]),('whole visit chord',path[:3910])]:
        original=code(poly)
        path_moves,word,n=find(original)
        check=original
        for move in path_moves:
            match=[new for kind,new in moves(check) if kind==move]
            assert len(match)==1
            check=match[0]
        assert check==word and trefoil(check)
        faces(check)
        print(name, len(original)//2, 'crossings; states',n,'moves',path_moves)
        print('Final Gauss code:',canonical(word))
        mirrored = tuple((i,1-o,-sign) for i,o,sign in original)
        _,mirror_word,_=find(mirrored)
        assert all(m[2] == -w[2] for m,w in zip(mirror_word,word))
    # Replace one final overpass by an underpass and reverse its partner.
    k = word[0][0]
    changed=tuple((i,1-o,-s) if i==k else (i,o,s) for i,o,s in word)
    assert not trefoil(changed)
    assert any(move[0]==2 and len(reduced)==2 for move,reduced in moves(changed))
    print('Controls: mirror reverses the terminal signs; one crossing switch permits a two-crossing removal')


if __name__=='__main__':
    main()
