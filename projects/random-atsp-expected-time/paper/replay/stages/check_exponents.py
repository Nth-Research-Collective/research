"""Rational checks on leading coefficients. These do not estimate lower order terms."""
from fractions import Fraction as F
for k in range(1,10001):
    beta=F(1,2*k+1)
    P=10**20/beta
    level=F(1,2)*(1-beta)
    assert level* (2+F(1,k))==1
    assert level-(1-beta/10)*(1-level)<-beta/2
    assert ((P-6)*beta/40-6)*F('6.8e-13')>1000
    assert (beta/2)*F('6.8e-13')>20*F('1e-14')*beta
    assert beta/2*10000*F('.68')/beta>100
assert F('.008')-F('.00101')>F('.0069')
assert F('.000005')*F('.0068')>F('3e-8')
assert F('.012')+F('.030')<F('.045')
assert F('.012')+F('.012')<F('.030')
assert F(9,11)+F(2,250)<F('.83')<F(21,25)
assert F('.60')+F('.06')<F('.69')
print("PASS asymptotic coefficients k=1..10000")
