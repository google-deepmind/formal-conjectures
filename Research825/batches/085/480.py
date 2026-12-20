"""ID 480. Test rough semiprime decomposition and Selberg quadratic form."""
from math import gcd,isqrt
from fractions import Fraction as F

N=6000
M=(N+1)**2
P=bytearray([1])*M
P[:2]=bytes(2)
for p in range(2,isqrt(M-1)+1):
    if P[p]: P[p*p::p]=bytes((M-1-p*p)//p+1)
small=[p for p in range(2,N+1) if P[p]]
hist=[0]*4
C=total=0
for n in range(1,N+1):
    L,U=n*n,(n+1)**2
    primes=P.count(1,L+1,U)
    assert primes
    total+=primes
    if n<9:continue
    semi=set()
    for p in small:
        if p>n:break
        if 2*p<=n:continue
        for j in range(1,5):
            q=L//p+j
            if p*q<U and P[q]:
                assert p<q and not P[p*q] and p*q not in semi
                hist[j-1]+=1
                semi.add(p*q)
    C+=len(semi)
    if n<=512:
        rough=bytearray([1])*(2*n)
        for p in small:
            if 2*p>n:break
            k=(-L-1)%p
            rough[k::p]=bytes((2*n-1-k)//p+1)
        assert sum(rough)==len(semi)+primes
        assert {k+L+1 for k,b in enumerate(rough) if b and not P[k+L+1]}==semi
print("480 n=1..6000, primes",total,"n=9..6000, rough composites",C,"offset histogram",hist)

for D in range(2,41):
    mu={1:1}; h={1:F(1)}; g={1:F(1)}
    for d in range(2,D+1):
        p=next(p for p in small if d%p==0)
        if d//p in mu and d%(p*p):
            mu[d]=-mu[d//p]
            g[d]=g[d//p]*F(2*p-1,p*p)
            h[d]=h[d//p]*F(2*p-1,(p-1)**2)
    G=sum(h.values())
    assert G>=sum(F(1,a) for a in range(1,isqrt(D)+1))**2
    w={d:sum(mu[r//d]*mu[r]*h[r] for r in mu if r%d==0)/(G*g[d]) for d in mu}
    assert w[1]==1 and all(abs(w[d])<=d for d in w)
    assert sum(w[d]*w[e]*g[d]*g[e]/g[gcd(d,e)] for d in w for e in w)==1/G
print("480 exact Selberg checks",39)
