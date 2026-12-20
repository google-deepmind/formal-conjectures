"""ID 558. Exact coefficients from a logarithmic derivative, checked against the product."""
from math import comb, isqrt

N = 3600
sigma = [0]*(N+1)
for d in range(1,N+1):
    for i in range(d,N+1,d):
        sigma[i] += d
tau = [0,1]
for n in range(2,N+1):
    q,r = divmod(-24*sum(sigma[j]*tau[n-j] for j in range(1,n)), n-1)
    assert r == 0
    tau.append(q)
L = 160
prod = [0,1]+[0]*(L-1)
for j in range(1,L):
    for n in range(L,j,-1):
        prod[n] += sum((-1)**i*comb(24,i)*prod[n-i*j] for i in range(1,min(24,n//j)+1))
assert prod == tau[:L+1] and tau[:4] == [0,1,-24,252]
assert all(tau[1:])
primes = [n for n in range(2,N+1) if all(n%d for d in range(2,isqrt(n)+1))]
for p in primes:
    for m in range(1,N//p+1):
        assert tau[m*p] == tau[p]*tau[m] - (p**11*tau[m//p] if m%p==0 else 0)
print(558, 'checked coefficients',N,'direct product',L,'primes',len(primes))
for M in [8,24,120,840,1680,2520]:
    hits = [p for p in primes if (p+1)%M==0 and tau[p]%M==0]
    for p in hits:
        a,b = 1,tau[p]
        for j in range(1,13):
            assert b != 0 and b%M == (1-j%2)
            if p**j<=N:
                assert b == tau[p**j]
            a,b = b,tau[p]*b-p**11*a
    print(558,M,len(hits),hits[:3])
