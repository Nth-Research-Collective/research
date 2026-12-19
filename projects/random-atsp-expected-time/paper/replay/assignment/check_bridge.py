"""Finite replay for the alternating cut construction in Section 18.2."""

def rotate(path, a, b):
    # a,b are zero-indexed positions of unused cuts z,w.
    return path[:a+1] + path[b+1:] + path[a+1:b+1]

def check_switch(m, cuts):
    ncuts = len(cuts)
    nxt = {i: (i+1) % m for i in range(m)}
    n = m
    seq = []
    for h, cut in enumerate(cuts):
        length = 1 + h % 4
        for i in range(length):
            nxt[n+i] = n+(i+1)%length
        seq.extend([n, cut])
        n += length
    new = dict(nxt)
    for v,w in zip(seq, seq[1:]+seq[:1]):
        new[v] = nxt[w]
    seen = set()
    x = 0
    while x not in seen:
        seen.add(x)
        x = new[x]
    assert x == 0 and len(seen) == n

def check_rotations(m, path, cuts):
    assert path[0] == (cuts[0]+1)%m and path[-1] == cuts[-1]
    assert sorted(path) == list(range(m))
    successor = {i: (i+1)%m for i in range(m)}
    for v,w in zip(cuts, cuts[1:]):
        successor[v] = (w+1)%m
    for x,y in zip(path, path[1:]):
        assert successor[x] == y
    check_switch(m, cuts)
    if len(cuts) >= 7:
        return 1
    third = m//3
    count = 1
    for a in range(third):
        if path[a] in cuts:
            continue
        for b in range(m-third,m-1):
            if path[b] in cuts:
                continue
            count += check_rotations(m, rotate(path,a,b), cuts + [path[a],path[b]])
    return count

def check_counts():
    # Floor/ceiling checks for the two contrasting forest cutoffs.
    for m in (10000,10001,31337):
        for u in (1000,1401,2*m,16*m):
            max_k = min(m,u)//1000
            exclusion = u//100
            biggest_cycle = u//100
            assert m//8-((m+99)//100+max_k) >= m/12
            assert u-((u+7)//8+max_k)-exclusion-u/8-biggest_cycle >= u/2
            assert min(((u+7)//8)*m/12,((m+99)//100)*u/2) >= m*u/200

if __name__ == "__main__":
    check_counts()
    total = sum(check_rotations(m,list(range(i+1,m))+list(range(i+1)),[i])
                for m in range(7,18) for i in range(m))
    print("alternating cuts and rotated path checks:", total)
