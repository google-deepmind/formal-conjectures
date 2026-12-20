"""ID 555. Exact segmented division and integral weighted-sieve sign, no floats."""
from math import isqrt,prod
from collections import Counter

def primes(Q):
    tab=bytearray([1])*(Q+1)
    for r in range(2,Q+1):
        if tab[r]:
            yield r
            tab[r*r::r]=bytes(len(range(r*r,Q+1,r)))

def test(n):
    q=2**n
    first=q//2+1
    N=[q*k+1 for k in range(first,q,2)]
    rest=N[:]
    fac=[[] for _ in N]
    for r in primes(q):
        if r==2:continue
        j=(-(q*first+1)*pow(2*q,-1,r))%r
        for i in range(j,len(N),r):
            assert rest[i]%r==0
            while rest[i]%r==0:
                fac[i].append(r)
                rest[i]//=r
    rough=Counter()
    positive=Counter()
    for x,f,d in zip(N,fac,rest):
        if d>1:
            assert d>q
            f.append(d)
        assert prod(f)==x
        if n<=11:
            assert (len(f)==1)==all(x%t for t in range(2,isqrt(x)+1))
        if f[0]**5<q**2:continue
        rough[len(f)]+=1
        M=[r for r in f if r**20<q**11]
        # W=4/11 - |M| + 20 log_q(prod(M))/11.
        if not M or prod(M)**20>q**(11*len(M)-4):
            assert len(f)<=3
            positive[len(f)]+=1
    assert sum(rough.values()) and max(rough)<=4
    print("555 n, rough Omega 1..4, positive W Omega 1..3",n,
          [rough[j] for j in range(1,5)],[positive[j] for j in range(1,4)])

for n in (8,10,11,12,14,16,18,19):test(n)
