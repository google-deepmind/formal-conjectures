"""Cross-check the GMP implementation with Python's isqrt on a subset."""
from math import isqrt
from pathlib import Path
from random import Random

def first_drop(n):
    assert n >= 2
    x=n
    for j in range(1,4097):
        x=isqrt(x**3 if x%2 else x)
        if x<n:
            assert x>=1
            return j
    raise AssertionError(n)

blocks=[(2,5000000,259,2693413)]
for line in Path(__file__).with_name('blocks.log').read_text().splitlines():
    a,b,k,_,t=line.split()
    blocks.append(tuple(map(int,(a,b,k,t))))
r=Random(473)
for a,b,k,t in blocks:
    assert a<=t<=b
    for n in [a,b]+r.sample(range(a,b+1),1000):
        d=first_drop(n)
        assert d<k or d==k and n>=t
print("Cross-checked",len(blocks),"blocks, boundaries and 1000 samples per block")
