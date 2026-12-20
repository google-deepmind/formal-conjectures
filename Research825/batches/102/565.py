"""ID 565. Sieve primality and complete small-factor windows at prime lengths."""
from math import isqrt, prod
from collections import Counter
XMAX,HMAX=100000,64
m=4*XMAX*HMAX+1
prime=bytearray([1])*(m+1)
prime[:2]=bytes(2)
for i in range(2,isqrt(m)+1):
    if prime[i]:
        prime[i*i::i]=bytes((m-i*i)//i+1)

for X in [1000,10000,XMAX]:
    ps=[p for p in range(X,2*X) if prime[p]]
    cand={p:[k for k in range(1,HMAX+1) if prime[2*k*p+1]] for p in ps}
    hits={p:[k for k in ks if pow(10,p,2*k*p+1)==1] for p,ks in cand.items()}
    for p in ps:
        for k in hits[p]:
            q=2*k*p+1
            assert pow(10,(q-1)//2,q)==1 and q<10**9 and p>10
            assert all(pow(10,z,q)==10%q for z in [1,p+1])
    for h in (4,16,HMAX):
        for label,table in [('candidate',cand),('divisor',hits)]:
            hist=Counter(sum(k<=h for k in ks) for ks in table.values())
            moments=[sum(v*prod(a-j for j in range(r)) for a,v in hist.items())
                     for r in range(1,4)]
            print(565,X,h,label,len(ps),hist[0],moments)

for p in range(7,128):
    if not prime[p]: continue
    for b in (2,3,10,p+1):
        R=(b**p-1)//(b-1)
        assert (R%p==0)==(b%p==1)
        if R%p==0:
            R//=p
        Q=2*p*HMAX+1
        direct=[q for q in range(2,Q+1) if prime[q] and R%q==0]
        rule=[q for q in range(2*p+1,Q+1,2*p)
              if prime[q] and b%q!=1 and pow(b,p,q)==1]
        assert direct==rule
for p in range(1000,2000):
    if not prime[p]: continue
    if all(not prime[2*k*p+1] or pow(10,p,2*k*p+1)!=1 for k in range(1,65)):
        R=(10**p-1)//9
        assert pow(2,R-1,R)!=1
        print(565,'composite passing divisor window',p)
        break
else:
    raise AssertionError
