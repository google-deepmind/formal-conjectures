"""Exact list minima, class overlaps and independent expectations, local 068."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import isqrt, prod

def primes(N):
    lo, hi = N**51, N**52
    p = 2
    while p**100 < hi:
        if p**100 >= lo and all(p % t for t in range(2, isqrt(p)+1)):
            yield p
        p += 1

def mask(N,p,a):
    return sum(1 << (x-1) for x in range(a or p,N+1,p))

def expectation(N,P):
    return N*(1-prod(Q(p-1,p) for p in P))

def solve(N):
    P = list(primes(N))
    seen = {0}
    for p in P:
        choices = [int.from_bytes(sha256(f"{N}/{p}/{i}".encode()).digest(),'big') % p for i in range(2)]
        rows = [mask(N,p,a) for a in choices]
        assert len(set(rows)) == 2
        seen = {s | r for s in seen for r in rows}
    low, high = min(s.bit_count() for s in seen), max(s.bit_count() for s in seen)
    assert 1024*low > N and len(seen)==2**len(P)
    print("068 N, primes, two-choice selections, min, max, single-choice mean", N,len(P),len(seen),low,high,expectation(N,P))

for N in [10000,30000,100000,200000]:
    solve(N)

N = 100
P = [11,13,17]
seen = [0]
for p in P:
    rows = [mask(N,p,a) for a in range(p)]
    w = N//p
    for s in seen:
        missing = sum(max(0,w-(r & ~s).bit_count()) for r in rows)
        assert missing <= s.bit_count() == sum((r & s).bit_count() for r in rows)
    seen = [s | r for s in seen for r in rows]
assert Q(sum(s.bit_count() for s in seen),len(seen)) == expectation(N,P)
print("068 toy interval, assignments, exact expectation",N,len(seen),expectation(N,P))
