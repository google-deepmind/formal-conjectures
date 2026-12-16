"""069. Exact prime-window transport, block bounds and projection coordinates."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod, lcm

def root(v,d):
    lo,hi=0,v+1
    while lo+1<hi:
        m=(lo+hi)//2
        if m**d<=v: lo=m
        else: hi=m
    return lo

def endpoints(n,a):
    c,d=a.numerator,a.denominator
    return tuple(root(s**d*n**c-1,d)+1 for s in (1,2))

def transport(n,a,b):
    # m=floor((ceil(2 n^a)/2)^(1/b)).
    h=endpoints(n,a)[1]
    return root(h**b.denominator//2**b.denominator,b.numerator)

def primes(lo,hi):
    return [p for p in range(max(lo,2),hi)
            if all(p%d for d in range(2,isqrt(p)+1))]

def masks(n,ps):
    return [[sum(1<<j for j in range(i,n,p)) for i in range(p)] for p in ps]

def optimum(rows):
    states={0}
    for R in rows:
        states={u|v for u in states for v in R}
    return min(u.bit_count() for u in states)

def check():
    count=0
    mismatches=[]
    grid=(F(1,3),F(1,2),F(2,3),F(3,4),F(4,5))
    for a,b in product(grid,repeat=2):
        if a>=b: continue
        for n in range(2,1001):
            m=transport(n,a,b)
            if endpoints(n,a)!=endpoints(m,b):
                mismatches.append((n,a,b,m))
                continue
            assert m<=n
            count+=1
    print('069 exact endpoint matches, early misses',count,len(mismatches))
    tests=0
    for a,b in [(F(1,2),F(2,3)),(F(1,3),F(1,2))]:
        for n in range(12,101):
            m=transport(n,a,b)
            if endpoints(n,a)!=endpoints(m,b): continue
            P=primes(*endpoints(n,a))
            if not P or prod(P)>20000: continue
            mn=optimum(masks(n,P))
            mm=optimum(masks(m,P))
            assert mn>=n//m*mm+optimum(masks(n%m,P))
            tests+=1
    print('069 exact minima comparisons',tests)
    # Naive rounding can add a prime on the left.
    n=26
    a,b=F(1,2),F(2,3)
    bad=root(n**3,4)
    assert 5 in primes(*endpoints(bad,b)) and 5 not in primes(*endpoints(n,a))
    assert endpoints(transport(n,a,b),b)==endpoints(n,a)
    print('069 lower-edge exception N, naive M, corrected M',n,bad,transport(n,a,b))
    # Generic rational coordinate change. The infinity projection maps to time 0.
    R=[F(0),F(1),F(2),F(-2),F(-3,4),F(7,3)]
    d=lcm(*[(1/(1+r)).denominator for r in R])
    ts=[int(d/(1+r)) for r in R]+[0]
    offset=-min(ts)
    width=max(ts)-min(ts)+1
    P=primes(64,128)
    L=128*width
    for mode in range(3):
        A=set()
        for p in P:
            first=(1,1+p//2,1+(p**2//7)%p)[mode]
            A.update(range(first,L+1,p))
            y=first+offset*p
            x=y+d*p
            assert x-y==d*p and y in A
            for r,t in zip(R,ts):
                assert (x+r*y)/(1+r)==first+(offset+t)*p in A
        # The independently proved 25-time bound in batch 010.
        assert width>=25 and len(P)**24<=len(A)**41
    print('069 rational projections, scale, timespan, distinct primes',len(ts),d,width,len(P))

if __name__=='__main__':
    assert __debug__
    check()
