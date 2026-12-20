"""Binary Goldbach, exact finite positive and negative controls."""
from math import isqrt, prod

limit = 2_000_000
mask = bytearray([1])*(limit+1)
mask[0:2]=b'\0\0'
for p in range(2, isqrt(limit)+1):
    if mask[p]:
        mask[p*p::p] = bytes((limit-p*p)//p+1)
primes = [p for p in range(2,limit+1) if mask[p]]
worst = (0,0)
for n in range(4,limit+1,2):
    for p in primes:
        assert 2*p <= n, n
        if mask[n-p]:
            if p>worst[0]:
                worst = p,n
            break
print('439 evens checked, largest least summand and first index',limit//2-1,worst)
q,r = max(zip(primes[1:],primes[2:]), key=lambda qr: qr[1]-qr[0])
g = r-q
block = range(r-1,r-1-2*(g//4),-2)
assert all(n-q>=g//2 and n<r for n in block)
assert all(not mask[n-p] for n in block for p in primes[:g] if p<n-q)
print('439 q,r, gap, evens in block, summand lower bound',q,r,g,len(block),g//2)
# In each central interval compare exact survivor count and the CRT bound.
cases=0
for n in [*range(6,160,2), 5000, 100000, 999998, 2_000_000]:
    lo=(n+2)//3
    L=n-2*lo+1
    sieve=bytearray([1])*L
    Q=A=E=1
    for k,p in enumerate(primes[:12],1):
        banned={0,n%p}
        for b in banned:
            i=(b-lo)%p
            if i<L:
                sieve[i::p]=bytes((L-1-i)//p+1)
        Q*=p
        A*=p-len(banned)
        E*=1+len(banned)
        count=sum(sieve)
        assert abs(Q*count-L*A)<=Q*(E-1)
        assert 2*(2*k-1)*A>=Q
        if n<=160:
            assert count==sum(all(a%t and (n-a)%t for t in primes[:k])
                              for a in range(lo,n-lo+1))
        if n==limit and k==10:
            print('439 N, k, central survivors, exact CRT lower bound rounded down',
                  n,k,count,L*A//Q-(E-1))
        cases+=1
print('439 CRT tests',cases)
