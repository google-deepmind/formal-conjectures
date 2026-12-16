"""Verify prime-gap witnesses without a primality oracle or floating point."""
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import json

rows, factors = json.loads(Path(__file__).with_name("pratt.json").read_text())
known = {2}
for n, primes in sorted((int(k), v) for k, v in factors.items() if k != '2'):
    a = n-1
    assert primes and len(primes) == len(set(primes))
    for q in primes:
        assert q in known and a % q == 0
        while a % q == 0:
            a //= q
        assert any(pow(b,n-1,n) == 1 and gcd(pow(b,(n-1)//q,n)-1,n) == 1
                   for b in range(2,min(200,n)))
    assert a == 1
    known.add(n)


def bounds(t, m=12):
    v = sum(2*t**k/k for k in range(1,2*m,2))
    return v, v + 2*t**(2*m+1)/((2*m+1)*(1-t*t))


def log_interval(p):
    a = p.bit_length()-1
    l, h = bounds(F(1,3))
    u, v = bounds(F(p-2**a,p+2**a))
    return a*l+u, a*h+v


def score(p,d):
    l, h = log_interval(p)
    return d/h**2, d/l**2


def display(t):
    x, y = t
    return (int(10**9*x), int(10**9*y)+1)


assert len(rows) == 85
scores = {}
interior = 0
for i,(p,d) in enumerate(rows):
    assert p in known and p+d in known
    if i:
        assert rows[i-1][0] < p and rows[i-1][1] < d
    for n in range(p+1,p+d):
        assert any(pow(b,n-1,n) != 1 for b in range(2,min(64,n)))
        interior += 1
    if p >= 11:
        scores[p] = score(p,d)
        assert scores[p][1] < 1

# Independently recover the initial records and check the n=4 restart.
N = 10**7
flags = bytearray([1])*(N+1)
flags[:2] = b'\0\0'
for k in range(2,isqrt(N)+1):
    if flags[k]:
        flags[k*k::k] = bytes((N-k*k)//k+1)
prev, idx, best, restart = 2, 0, 0, 0
prefix = []
for p in range(3,N+1,2):
    if not flags[p]:
        continue
    d = p-prev
    if d > best:
        prefix.append([prev,d])
        best = d
    if idx >= 4 and d > restart:
        scores[prev] = score(prev,d)
        assert scores[prev][1] < 1
        restart = d
    prev, idx = p, idx+1
assert prefix == rows[:len(prefix)] and rows[len(prefix)][0] > N
assert idx == 664578 and prev == 9999991
winner = max(scores,key=lambda p:scores[p][0])
assert all(p == winner or scores[p][1] < scores[winner][0] for p in scores)
last = rows[-1][0]
lo, hi = log_interval(last)
assert int(lo**2) == int(hi**2)
print("372 verified primes, gap interiors, records in prefix, checked gaps from n=4",
      len(known), interior, len(prefix), idx-4)
print("372 largest tested ratio and final ratio in billionths",winner,
      display(scores[winner]), last, display(scores[last]), "floor(log²)", int(lo**2))
