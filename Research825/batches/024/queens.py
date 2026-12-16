"""ID 122. Exact diagonal pair histograms over all permutations."""
from collections import Counter
from itertools import permutations
from math import comb, factorial
from fractions import Fraction


def histogram(n):
    hist=Counter()
    for perm in permutations(range(n)):
        counts=[0]*(4*n)
        hits=0
        for i,j in enumerate(perm):
            # Two disjoint ranges for difference and sum labels.
            a,b=j-i+n,2*n+i+j
            hits+=counts[a]+counts[b]
            counts[a]+=1
            counts[b]+=1
        hist[hits]+=1
    return hist


for n in range(10):
    h=histogram(n)
    assert sum(h.values())==factorial(n)
    assert h[0]==[1,1,0,0,2,10,4,40,92,352][n]
    if n>=2:
        assert Fraction(sum(t*m for t,m in h.items()),factorial(n))==Fraction(2*n-1,3)
    if n>=5:
        r=n//2
        m=comb(r,2)
        tail=sum(v for t,v in h.items() if t>=m)
        assert tail>=factorial(n-r)
        alias=sum(v for t,v in h.items() if t>0 and t%m==0)
        assert alias<=tail
        print('122 n, Q, modulus, positive aliases, full tail',n,h[0],m,alias,tail)
