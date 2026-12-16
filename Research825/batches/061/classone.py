"""ID 356. Exact continued-fraction norm-coverage test for squarefree d = 2,3 mod 4."""
from math import isqrt

def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))

def period(d):
    m=isqrt(d)
    u,v,a=0,1,m
    h0,h,k0,k=0,1,1,0
    seen=set()
    while True:
        h0,h=h,a*h+h0
        k0,k=k,a*k+k0
        u=a*v-u
        assert (d-u*u)%v==0
        v=(d-u*u)//v
        assert v>0 and abs(h*h-d*k*k)==v
        a=(m+u)//v
        if (u,v) in seen:
            break
        seen.add((u,v))
        yield v
    assert (u,v)==(m,d-m*m)

bound=50000
primes=[q for q in range(2,isqrt(bound)+1) if prime(q)]
tot=good=ptot=pgood=0
first={}
largest=0
for d in range(2,bound+1):
    if d%4 not in (2,3) or any(d%(q*q)==0 for q in primes if q*q<=d):
        continue
    wanted={q for q in primes if q*q<d and
            (q==2 or pow(d,(q-1)//2,q)!=q-1)}
    cf=list(period(d))
    largest=max(largest,len(cf))
    missing=wanted-set(cf)
    tot+=1
    good+=not missing
    if d%4==3 and prime(d):
        ptot+=1
        pgood+=not missing
        for threshold in (0,10,20,50):
            if missing and min(missing)>threshold:
                first.setdefault(threshold,(d,min(missing),len(cf)))
    if d in (2,3,6,7,11,14,19,23,31,43):
        assert not missing
    if d in (10,15):
        assert 2 in missing
print('356 all, h=1, prime 3 mod 4, h=1, longest period',tot,good,ptot,pgood,largest)
print('threshold: first (prime radicand, first missing prime, period)',first)
