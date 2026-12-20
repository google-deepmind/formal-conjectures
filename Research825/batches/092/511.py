"""ID 511. Strict record test with certified integer logarithmic coordinates."""
from math import isqrt
from fractions import Fraction as F
from itertools import combinations

def log_floor_square(n):
    def log2atanh(t):
        assert 0<=t<=F(1,3)
        lower=2*sum(t**j/j for j in range(1,24,2))
        return lower,lower+2*t**25/(25*(1-t*t))
    k=n.bit_length()-1
    a,b=log2atanh(F(1,3))
    c,d=log2atanh(F(n-2**k,n+2**k))
    low,high=(k*a+c)**2,(k*b+d)**2
    assert int(low)==int(high)
    return int(low)

def energy(points):
    v=w=a=b=0
    for A,B in points:
        assert A>a and B>=b
        v+=(A-a)*max(A-B,0)
        w+=(B-b)*max(B-A,0)
        assert max(A-B,0)**2<=2*v
        assert max(B-A,0)**2<=2*w
        a,b=A,B
    return v,w

n=0
for k in range(1,6):
    for a in combinations(range(1,11),k):
        for b in combinations(range(1,11),k):
            energy(zip(a,b))
            n+=1
print('511 tested increasing pairs',n)
limit=30_000_000
sieve=bytearray([1])*(limit+1)
for p in range(2,isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes((limit-p*p)//p+1)
p=2
record=ties=0
points=[]
for q in range(3,limit+1,2):
    if not sieve[q]:continue
    g=q-p
    if g>record:
        points.append((g,log_floor_square(p)))
        record=g
    elif g==record:
        ties+=1
    p=q
assert points[:3]==[(1,0),(2,1),(4,3)]
print('511 records',len(points),'ties excluded',ties,'last',points[-1],
      'directional totals',energy(points))
