from itertools import permutations, product
from random import Random
from atsp import exact_atsp, cycles

def brute(c):
    n = len(c)
    return min(sum(c[i][j] for i, j in zip((0,)+p,p+(0,)))
               for p in permutations(range(1,n)))

def check(c,base):
    target = brute(c)
    for s in [None, len(c)]:
        value, p = exact_atsp(c, base, test_cutoff=s)
        if not (sorted(p)==list(range(len(c))) and len(cycles(p))==1 and
                value == target == sum(c[i][j] for i,j in enumerate(p))):
            raise AssertionError((c,base,target,value,p))
    return 2

def main():
    rng = Random(20261218)
    tests = 0
    for n in [2,3,4]:
        for bits in product((0,1),repeat=n*(n-1)):
            x=iter(bits)
            c=[[next(x) if i!=j else None for j in range(n)] for i in range(n)]
            tests += check(c,1)
    for n in range(5,10):
        for base in [7, 2**40]:
            for _ in range(12):
                c=[[rng.randrange(base+1) if i!=j else None for j in range(n)] for i in range(n)]
                tests += check(c,base)
    print('PASS solver calls=%d matrices=%d (default cutoff and stress cutoff)'%(tests,tests//2))
if __name__=='__main__':
    main()
