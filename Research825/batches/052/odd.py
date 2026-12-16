"""ID 313: unrestricted exponents at the two largest primes.
No primality screen is required for a computed last base."""
from math import isqrt
from functools import lru_cache

@lru_cache(maxsize=200000)
def prime(p):
    return p>=3 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2))

def last(a,b,low,required=None):
    if a<=b:
        return
    q=(a-1)//(a-b)
    if q<=low or q%2==0 or (required is not None and q!=required):
        return
    counts[2]+=1
    if (b+1)%q:
        return
    u=b+1-q
    v=a-q*(a-b)
    while v<u:
        v*=q*q
        assert v!=u,(a,b,q)

def solve(a,b,low,k):
    d=a-b
    if d<=0:
        return
    # (1-1/p)^k < b/a, hence pd < ka.
    for p in range(low+2 if low%2 else low+1,(k*a+d-1)//d,2):
        if b*p**k<=a*(p-1)**k:
            break
        if not prime(p):
            continue
        if k>2:
            for e in (2,4):
                z=p**e
                solve(a*z,b*((p*z-1)//(p-1)),p,k-1)
            continue
        counts[0]+=1
        u=d*p-a
        assert u!=0
        z=p*p
        while (z*(-u)<b if u<0 else z*u<2*b*a*(p-1)):
            counts[1]+=1
            last(a*z,b*((p*z-1)//(p-1)),p)
            z*=p*p
        if u>0:
            q=(a*(p-1)-1)//u
            if q>p and q%2:
                counts[3]+=1
                w=q*q
                while w<2*b*p:
                    last(a*w,b*((q*w-1)//(q-1)),1,p)
                    w*=q*q

for k,end in [(3,9),(4,5),(5,2)]:
    for j in range(1,end+1):
        counts=[0]*4
        solve(2**j,2**j-1,2**j,k)
        print(k,j,*counts,flush=True)
