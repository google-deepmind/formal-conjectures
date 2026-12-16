"""ID 383. Compare multiplicative exponents with prime pairs, exactly."""
from math import gcd,isqrt,lcm
from fractions import Fraction
from collections import Counter

N=1_000_000
b=2*N+1
spf=list(range(b+1))
for r in range(2,isqrt(b)+1):
    if spf[r]==r:
        for i in range(r*r,b+1,r):
            if spf[i]==i:
                spf[i]=r

def ex_phi_odd(x):
    exponent=phi=1
    while x>1:
        r=spf[x]
        x//=r
        v=r-1
        while x%r==0:
            x//=r
            v*=r
        exponent=lcm(exponent,v)
        phi*=v
    return exponent,phi

def tot(x):
    y=x
    while x>1:
        r=spf[x]
        y-=y//r
        while x%r==0:
            x//=r
    return y

def order(a,m):
    v=1
    for j in range(1,m+1):
        v=v*a%m
        if v==1:
            return j
    raise AssertionError

buckets=Counter()
largest=Fraction(0)
record=None
brute=0
for p in range(3,N+1,2):
    if spf[p]!=p:
        continue
    a=p-1
    q=2*p+1
    e,phi=ex_phi_odd(q)
    maximum=lcm(a,e)
    index=a*phi//maximum
    answer=spf[q]==q
    threshold=p*a//2
    assert (maximum>threshold)==answer==(index==2)
    assert maximum==p*a if answer else maximum<threshold
    if not answer:
        gap=a*(q+1)-4*maximum
        assert gap>0 and gap**2>4*a*a*q
    buckets[min(index,5)]+=1
    if not answer and maximum*largest.denominator>largest.numerator*threshold:
        largest=Fraction(maximum,threshold)
        record=(p,q,maximum,threshold)
    if p<=53:
        m=p*q
        orders=Counter(order(t,m) for t in range(1,m) if gcd(t,m)==1)
        assert max(orders)==maximum
        assert sum(v for u,v in orders.items() if u>threshold)==(
            (3 if p%4==3 else 2)*tot(a)*a if answer else 0)
        brute+=1
print('383 odd primes, pairs, index 4, index >4, direct group checks',
      sum(buckets.values()),buckets[2],buckets[4],buckets[5],brute)
print('largest composite ratio',largest,record)
