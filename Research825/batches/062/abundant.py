"""ID 362. Certify absence of threshold collisions down to T(10^8,1).
All numerical enclosures are integer pairs in units of 2^-96.
"""
from functools import lru_cache
from math import isqrt

X = 10**8
U = 1 << 96

def ceildiv(n, d):
    return (n+d-1)//d

def logsmall(n, d):
    # log(n/d) = 2 atanh(z), 0 <= z <= 1/3.
    assert d <= n <= 2*d
    a, b = n-d, n+d
    l, h = U*a//b, ceildiv(U*a,b)
    lo = hi = 0
    j = 1
    while True:
        lo += 2*l//j
        hi += ceildiv(2*h,j)
        j += 2
        l, h = l*a*a//(b*b), ceildiv(h*a*a,b*b)
        # 2 z^j/(j(1-z^2)) <= 9 z^j/(4j)
        if 9*h <= 4*j:
            return lo, hi+1

L2, H2 = logsmall(2,1)

@lru_cache(None)
def logint(p):
    e = p.bit_length()-1
    l, h = logsmall(p,1<<e)
    return e*L2+l, e*H2+h

def threshold(p, a):
    s = (p**(a+1)-p)//(p-1)
    l, h = logsmall(s+1,s)
    x, y = logint(p)
    return U*l//y, ceildiv(U*h,x)

def cmp(x, y):
    assert x[1] < y[0] or x[0] > y[1], (x, y)
    return 1 if x[0] > y[1] else -1

def primes(m):
    marked = set()
    for p in range(2,m+1):
        if p not in marked:
            yield p
            marked.update(range(p*p,m+1,p))

cut = threshold(X,1)
higher = []
for p in primes(isqrt(2*(X+1))):
    a = 2
    while cmp(t := threshold(p,a), cut) > 0:
        higher.append((t,p,a))
        a += 1
higher.sort()
for (x,_,_), (y,_,_) in zip(higher,higher[1:]):
    assert cmp(x,y) < 0

# Bracket among ALL integer first thresholds, including composite bases.
gap = None
for t,p,a in higher:
    l, h = 2, X
    assert cmp(threshold(l,1),t) > 0 and cmp(t,cut) > 0
    while h-l > 1:
        m = (l+h)//2
        if cmp(threshold(m,1),t) > 0:
            l = m
        else:
            h = m
    d = min(threshold(l,1)[0]-t[1], t[0]-threshold(h,1)[1])
    assert d > 0
    gap = min(gap or (d,p,a,l,h), (d,p,a,l,h))
print('higher events, max prime, max level', len(higher),
      max(p for _,p,_ in higher), max(a for _,_,a in higher))
print('minimum certified lower gap (units 2^-96), p,a,l,h', gap)
