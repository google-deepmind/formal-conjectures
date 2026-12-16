"""ID 333. Test one specified odd square root and all possible binary valuations."""
from math import isqrt
from collections import Counter

limit=1000000
sieve=list(range(limit+1))
for p in range(2,isqrt(limit)+1):
    if sieve[p]==p:
        for i in range(p*p,limit+1,p):
            sieve[i]=p

def sigma_sq(u):
    v=1
    while u>1:
        p=sieve[u]
        t=1
        while u%p==0:
            t=t*p*p+p+1
            u//=p
        v*=t
    return v

def valuation(n):
    return (n & -n).bit_length()-1

def sigma_root(v):
    if v<=limit:
        return sigma_sq(v)
    ans=1
    p=3
    while p*p<=v:
        t=1
        while v%p==0:
            v//=p
            t=t*p*p+p+1
        ans*=t
        p+=2
    return ans if v==1 else ans*(1+v+v*v)

counts=Counter()
largest=0
for u in range(1,limit+1,2):
    s=sigma_sq(u)
    largest=max(largest,valuation(s+1))
    for a in range(valuation(s+1)+1):
        m=(u*u)<<a
        z=(s<<(a+1))-s
        n=z-m-1
        counts['even' if a else 'odd']+=1
        if n<=0 or n==m:
            continue
        b=valuation(n)
        assert b>=a and bool(b)==bool(a)
        v=isqrt(n>>b)
        if v*v!=n>>b:
            continue
        counts['square even' if a else 'square odd']+=1
        t=sigma_root(v)
        assert (t<<(b+1))-t != z,(m,n)
print("333",limit,largest,sorted(counts.items()))
