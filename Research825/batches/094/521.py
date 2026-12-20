"""Finite difference obstruction and a bin bound. Exact rational arithmetic."""
from fractions import Fraction as F
from collections import Counter
from math import comb
from itertools import combinations_with_replacement

for n in range(1,21):
    t = [F(i+1,n+2) for i in range(n+1)]
    x = [1/u-1 for u in t]
    w = lambda y: y/(1+y)**4
    weights = [(-1)**i * comb(n,i) / w(y) for i,y in enumerate(x)]
    assert all(sum(a*w(y)/(1+y)**j for a,y in zip(weights,x)) == 0 for j in range(n))
    assert sum(a*w(y)/(1+y)**n for a,y in zip(weights,x)) != 0
    assert sum(a for a,y in zip(weights,x) if (x[1]+x[0])/2<=y<=x[0]+1)>0
print("521 matching weighted moment prefixes through length",n)
cases=0
for Z in combinations_with_replacement(range(12),5):
    bins=Counter(i//3 for i in Z)
    S=sum(z*z for z in bins.values())
    diff=Counter(i-j for i in Z for j in Z)
    assert S<=sum(v for k,v in diff.items() if abs(k)<3)
    for r in range(-4,5):
        assert sum(diff[k] for k in range(3*r,3*r+3))<=2*S
    cases+=1
print("521 multisets for bin estimate",cases)
