#!/usr/bin/env python3
"""Check matching data of Aldous & Percus, PNAS 100 (2003), p.11213, Table 1.
DOI 10.1073/pnas.1635191100. Use integer thousandths, no binary floating point.
"""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

distances = [112,156,190,219,244,267,287,306,323,340]
excesses = [4,10,17,24,35,42,53,67,80,89]
rows = [(F(i,50), F(d,1000), F(e,1000))
        for i,(d,e) in enumerate(zip(distances,excesses),1)]
dq=F(1,2000)
dp=F(1,200)
print('lambda    minimum excess minus maximum price times distance')
for p,d,e in rows:
    gap=e-dq-(p+dp)*(d+dq)
    assert gap>0
    print(p,gap)

# Necessary inequalities for any common scale r on excess relative to price*distance.
def scale_bounds(i,j):
    p,x,u=rows[i]
    q,y,v=rows[j]
    assert y-x>2*dq and v-u>2*dq
    return ((p-dp)*(y-x-2*dq)/(v-u+2*dq),
            (q+dp)*(y-x+2*dq)/(v-u-2*dq))

lower=scale_bounds(8,9)[0]
upper=scale_bounds(6,7)[1]
assert lower==F(7,25)>F(33,130)==upper
print('required scale at least',lower,'and at most',upper)

# One update with identical incoming marks and a strict score gap.
# The printed branch lowers the score. A surcharge raises it.
for price,d,_ in rows:
    lengths=[F(i+1) for i in range(7)]
    X=[d-(i%3)*F(1,11) for i in range(7)]
    Y=Z=X
    scores=[w-x for w,x in zip(lengths,X)]
    j=min(range(7),key=scores.__getitem__)
    assert sorted(scores)[1]-scores[j]>price
    z=min(w-y for w,y in zip(lengths,Y))
    def candidate(sign):
        return min(w+sign*price-Z[i] if i==j else w-Y[i]
                   for i,w in enumerate(lengths))
    assert candidate(+1)==z+price and candidate(-1)==z-price
print('PASS single-row violations, incompatible scales and one-step sign test')

# Treat the printed price and disagreement columns as exact for this
# diagnostic only. Sum the adjacent supporting-slope inequalities from zero.
p0=x0=lo=hi=F(0)
den=actual=lower=upper=F(0)
for p,d,e in rows:
    lo+=p0*(d-x0)
    hi+=p*(d-x0)
    lower+=lo*d**3
    upper+=hi*d**3
    actual+=e*d**3
    den+=d**6
    p0,x0=p,d
assert lo==F('0.01912') and hi==F('0.02592')
assert F('0.46437') < lower/den <= upper/den < F('0.68396')
assert F('2.30623') < actual/den < F('2.30624')
p,d,_=rows[0]
assert F('0.53146') < p/(3*d**2) < F('0.53147')
print('last excess from exact printed distances and prices in',lo,hi)
print('through-origin cubic fit bounds',lower/den,upper/den)
print('published pairs, through-origin cubic fit',actual/den)
print('first price over three times squared disagreement',p/(3*d**2))
print('PASS reconstructed excess bounds and fit')
