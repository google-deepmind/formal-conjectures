"""Lindemann-Weierstrass exponent grouping, no floating-point evaluation."""
from itertools import product
from collections import Counter

triples = list(product((-1,0,1), repeat=3))
powers = list(product(range(3), repeat=3))
values = {v:[sum(a*b for a,b in zip(v,k)) for k in powers] for v in triples}
count = Counter()
for u,v,w in product(triples, repeat=3):  # columns of the numerator matrix
    a,b,c=u
    d,e,f=v
    g,h,i=w
    det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    size=len(set(zip(values[u],values[v],values[w])))
    assert (size==27)==(det!=0)
    count[bool(det)]+=1
print('578 singular with collision, invertible without',count[False],count[True])
assert sum(count.values())==3**9
