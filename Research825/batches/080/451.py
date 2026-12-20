"""Hardy-Littlewood I. Exact integer pair counts and rational singular weights."""
from fractions import Fraction as Q
from itertools import accumulate
from math import isqrt, prod

N = 200_000
prime = bytearray([1])*(3*N+1)
prime[0:2] = b'\0\0'
for p in range(2,isqrt(3*N)+1):
    if prime[p]:
        prime[p*p::p] = bytes((3*N-p*p)//p+1)
pi = list(accumulate(prime))
P = [p for p in range(3,N+1,2) if prime[p]]
def count(n,j):
    return sum(prime[p+2*j] for p in P if p<=n)
def sum_pairs(n,H):
    return sum(pi[p+2*H]-pi[p] for p in P if p<=n)
for n,H in [(2,1),(9,4),(511,80),(2000,300),(10000,1000)]:
    assert sum_pairs(n,H)==sum(count(n,j) for j in range(1,H+1))
print('451 N, H, total pairs',N,N,sum_pairs(N,N))
print('451 equal singular constants, counts at gaps 2^k', [count(N,1<<k) for k in range(6)])
assert count(N,1)!=count(N,2)
# A prime tuple can occur without being admissible.
assert [p for p in P if prime[p+2] and prime[p+4]]==[3]
assert {h%3 for h in (0,2,4)}=={0,1,2}

for H in [1,2,5,16,63,128,511,1024]:
    ps = [p for p in P if p<=H]
    c = prod((1-Q(1,(p-1)**2) for p in ps),start=Q(1))
    g = [Q(0)]*(H+1)
    g[1] = Q(1)
    for p in ps:
        for d in range(H//p,0,-1):
            g[d*p] = g[d]/(p-2)
    divisor = sum(g[d]*(H//d) for d in range(1,H+1))
    direct = sum(prod(Q(p-1,p-2) for p in ps if j%p==0) for j in range(1,H+1))
    assert direct==divisor
    assert sum(d*g[d] for d in range(1,H+1))<=3*H
    # Finite C_2 product encloses the infinite product by telescoping.
    assert 0<2*c*divisor/H<=2
    if H>=2:
        lo = 2*c*divisor/H*Q(H-1,H)
        hi = 2*c*divisor/H
        print('451 H, outward mean bounds times 10^6',H,lo*10**6//1,-(-hi*10**6//1))
