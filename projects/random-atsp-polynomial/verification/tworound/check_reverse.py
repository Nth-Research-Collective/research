"""Enumerate ordinary paths, reverse their increments and recover each cell."""
from random import Random
from atsp import prepare, assignment

def optimum(c,force=None):
    n = len(c)
    fixed = [-1]*n
    if force is not None:
        i,j = force
        fixed[i] = j
    return assignment(c,tuple(fixed),frozenset())

def inspect(c,clauses):
    n = len(c)
    # A filler larger than every assignment cost enforces each prohibition.
    filler = 1+n*max(max(row) for row in c)
    seen = set()
    def explore(mat,order,delta):
        key,p = optimum(mat)
        if key>=filler or order in seen:
            raise AssertionError(('path',order))
        seen.add(order)
        recovered = [list(row) for row in mat]
        for (i,j),dy in reversed(list(zip(order,delta))):
            a = optimum(recovered)[0]
            recovered[i][j]=0
            b = optimum(recovered,(i,j))[0]
            x = a-b-dy
            if x!=c[i][j]:
                raise AssertionError(('reverse',order,i,j,x,c[i][j]))
            recovered[i][j]=x
        if recovered!=c:
            raise AssertionError(('original',order))
        violated = next((z for z in clauses if all(p[i]==j for i,j in z)),None)
        if violated is None:
            return
        for i,j in violated:
            child = [list(row) for row in mat]
            child[i][j] = filler
            np = optimum(child)[0]
            if np<key:
                raise AssertionError('cost decrease')
            explore(child,order+((i,j),),delta+(np-key,))
    explore(c,(),())
    return len(seen),sum(map(len,seen)),max(map(len,seen))

def main():
    rng = Random(20261218)
    cnt=paths=entries=depth=0
    for n in range(4,14):
        for a in range(24):
            base = 7 if a%2 else 2**40
            c = [[None if i==j else rng.randrange(base+1) for j in range(n)]
                 for i in range(n)]
            cost,first,_,second = prepare(c,base,test_cutoffs=(max(2,n//2),n))
            x,y,z = inspect(cost,first+second)
            cnt+=1
            paths+=x
            entries+=y
            depth=max(depth,z)
    print('PASS reverse substitutions, matrices=%d paths=%d entries=%d max_depth=%d'
          %(cnt,paths,entries,depth))
if __name__=='__main__':
    main()
