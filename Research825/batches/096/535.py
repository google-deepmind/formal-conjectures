"""Finite check for local 535. Python 3.8+, run without -O."""
from math import isqrt

N = 4096
M = N*(N+1)
flags = bytearray([1])*(M+1)
flags[:2] = bytes(2)
for p in range(2, isqrt(M)+1):
    if flags[p]:
        flags[p*p::p] = bytes((M-p*p)//p+1)

def counts(x):
    answer = []
    for n in (x*x-x, x*x):
        strict = flags.count(1, n+1, n+x)
        assert strict == flags.count(1, n+1, n+isqrt(n)+1)
        answer.append(strict)
    return tuple(answer)

table = {x: counts(x) for x in range(2, N+1)}
assert all(min(v)>0 for v in table.values())
print('halves tested', 2*len(table))
print('minima x >= 2048', [min((v[i], x) for x, v in table.items() if x>=2048) for i in range(2)])
# Negative control, deleting only the right interior at each cube.
cubes = {k**3 for k in range(2, 17)}
for x in cubes:
    flags[x*x+1:x*x+x] = bytes(x-1)
assert {x for x in table if min(counts(x)) == 0} == cubes
for y in (64, 512, 2048):
    h = isqrt(y)
    starts = set(range(y, 2*y-h+1))
    dirty = {s for s in starts if any(s<=t<s+h for t in cubes)}
    k = sum(y<=t<2*y for t in cubes)
    assert len(dirty) <= k*h
    print('control Y,h,exceptions,affected,total', y,h,k,len(dirty),len(starts))
