import sys
sys.dont_write_bytecode=True
from tower import *
x=log(log(const(2)))
assert -D<x[0]<=x[1]<0
check(640,x)
assert exp(exp(x))[0]<=2*D<=exp(exp(x))[1]
gap(640,x)
# Check distinct Laurent exponent differences after clearing negative powers.
from itertools import product
from math import prod
seen=set()
for v in product(range(-2,3),repeat=7):
    prime=v[:3]
    new=v[3:]
    # Rational component from 2,3,5 and exponents on pi, log 2, log 3, log 5.
    coeff=tuple(prod(p**max(s*k,0) for p,k in zip((2,3,5),prime)) for s in (1,-1))
    mon=tuple((max(k,0),max(-k,0)) for k in new)
    key=coeff,mon
    assert key not in seen
    seen.add(key)
assert len(seen)==5**7
print(640,'Laurent normal forms on three primes',len(seen))
