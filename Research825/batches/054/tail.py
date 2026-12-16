"""320. Prime test and cubic dilation covers, with synthetic stress test."""
from math import isqrt
from fractions import Fraction


def sieve(lo, hi):
    data = bytearray([1])*(hi-lo)
    for d in range(2, isqrt(hi-1)+1):
        # lo exceeds every d in this loop.
        first = (-lo) % d
        data[first::d] = bytes(len(data[first::d]))
    return [lo+i for i,v in enumerate(data) if v]


def large(p,q,d):
    # sqrt(q)-sqrt(p) >= 1/d
    x = d*d*(q-p)-1
    return x >= 0 and x*x >= 4*d*d*p


def floor_root(p):
    a,b = 0,p+1
    while b-a>1:
        c=(a+b)//2
        if c**3<=p:
            a=c
        else:
            b=c
    return a


def centres(p):
    m = 1
    while m**3 <= 2*p:
        if p <= 3*m**3:
            yield Fraction(p,m**3)
        m += 1


def covers_unit(cs, r):
    # Open balls, including coverage at 1 and 2.
    t = None
    for c in sorted(cs):
        if t is None:
            if c-r < 1 < c+r:
                t = c+r
        elif c-r < t:
            t = c+r
        else:
            break
    return t is not None and t > 2


lo = 2**26
hi = lo + 2**20
primes = sieve(lo,hi+1024)
assert primes[-1]>hi
pairs = [(p,q) for p,q in zip(primes,primes[1:]) if p<hi]
assert not any(large(p,q,1) for p,q in pairs)
stress = [(p,q) for p,q in pairs if large(p,q,200)]
print("320 actual gaps, failures, stress cases",len(pairs),0,len(stress))
assert stress
for j in range(11,16):
    p = 2**(3*j)+1
    s = isqrt(p-1)+1
    q = p+2*s+2
    assert large(p,q,1)
    stress.append((p,q))

for p,q in stress:
    cs = list(centres(p))
    r = Fraction(64,isqrt(p-1)+1)
    h = Fraction(8, floor_root(p))
    assert h**3 < r*r
    assert covers_unit(cs,h)
    if p>hi:
        # Count disjoint original windows inside [1,2].
        assert not covers_unit(cs,r)
        inside = [c for c in cs if 1+r<c<2-r]
        assert all(x-y > 2*r for x,y in zip(inside,inside[1:]))
        print("320 synthetic",p,len(cs),sum(1+r<c<2-r for c in cs))
