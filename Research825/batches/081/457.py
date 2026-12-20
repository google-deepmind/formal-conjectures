"""Finite checks for ID 457. Python 3.10+, no external packages."""
from fractions import Fraction as F
from math import lcm

X, Y = 10**6, 10
Z = Y**2
s = [0]*(X+1)
lo = [0]*(X+1)
hi = [0]*(X+1)
for p in range(2, X+1):
    if not lo[p]:
        for m in range(p, X+1, p):
            if not lo[m]:
                lo[m] = p
            hi[m] = p
    for m in range(2*p, X+1, p):
        s[m] += p
count = [0]*4
seen = set()
for n in range(2, X+1):
    if not s[n] or (n-1) % s[n] or n-1 < 2*s[n]:
        continue
    k, p, q = (n-1)//s[n], lo[n], hi[n]
    assert 2 <= k < p
    if p > Y:
        count[0] += 1
    elif q <= Z:
        count[1] += 1
    elif n % (q*q) == 0:
        count[2] += 1
    else:
        m = n//q
        sigma = s[m]+m+1
        assert ((k+1)*m-k*sigma)*q == k*sigma-k+1 > 0
        assert (k, m) not in seen
        seen.add((k, m))
        count[3] += 1
print("457 through", X, "total", sum(count), "rough/smooth/square/linear", count)
hits = set()
for t in range(1, 100001):
    p, q, k = 3*t+2, 6*t+7, 2*t+1
    if p==lo[p] and q==lo[q]:
        n = p*p*q
        assert n-1 == k*(p+p*p+q+p*q)
        hits.add(n)
print("prime pair construction t=1..100000",len(hits),max(hits))

def check_sieve(y):
    mu, phi = {1:1}, {1:1}
    for r in range(2, y+1):
        p = lo[r]
        if (r//p) % p and r//p in mu:
            mu[r] = -mu[r//p]
            phi[r] = phi[r//p]*(p-1)
    G = sum(F(1,a) for a in phi.values())
    assert G >= sum(F(1,j) for j in range(1,y+1))
    w = {d:sum(F(d*mu[r//d]*mu[r],phi[r])/G for r in mu if r%d==0) for d in mu}
    assert w[1]==1 and max(map(abs,w.values()))<=y*y
    assert sum(a*b/lcm(d,e) for d,a in w.items() for e,b in w.items())==1/G
    M = 10000
    total = sum(a*b*(M//lcm(d,e)) for d,a in w.items() for e,b in w.items())
    assert 1+sum(lo[i]>y for i in range(2,M+1)) <= total <= M/G+y**6

for y in range(2,51):
    check_sieve(y)
print("49 exact sieve weight checks passed")
