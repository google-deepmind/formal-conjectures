"""ID 371. Exact finite check of the deterministic comparison sets."""
from fractions import Fraction
from math import isqrt

X = 1 << 20
sieve = bytearray([1])*(2*X+1)
sieve[:2] = bytes(2)
for i in range(2, isqrt(2*X)+1):
    if sieve[i]:
        sieve[i*i::i] = bytes((2*X)//i-i+1)
primes = [p for p, ok in enumerate(sieve) if ok]
# Twenty terms of 2 atanh(1/3) with a geometric remainder.
low = sum(Fraction(2, j*3**j) for j in range(1,41,2))
high = low + Fraction(9,4*41*3**41)

def target(k,c):
    a,b = int(c*k*k*low**2), int(c*k*k*high**2)
    assert a == b
    return a

def modulus(k):
    m = 1
    for p in primes:
        if p*m > k:
            return m
        m *= p

def pairs(S, h):
    return sum(i+h in S for i in S)

def run(c):
    levels = {k:target(k,c) for k in range(1,22)}
    A = [p for p in primes if (k:=p.bit_length()-1)<10 or
         p >= (1<<k)+4*levels[k]]
    old = set(p for p in A if p < X)
    lost = set(p for p in primes if p < X) - old
    new = set()
    forced = 0
    for p,q in zip(A,A[1:]):
        if p>=X:
            break
        k = p.bit_length()-1
        if k<9:
            continue
        t,m = levels[k],modulus(k)
        def snap(a,b):
            return 1+m*((a-b)//(b*m))
        points = [p]
        l = p
        if q-p >= 2*t:
            l += t
            points.append(snap(l,1))
            forced += 1
            assert t-m <= points[-1]-p <= t
        r = (q-l+t-1)//t
        points += [snap(r*l+j*(q-l),r) for j in range(1,r)] + [q]
        for x,y in zip(points,points[1:]):
            assert 0 < y-x <= t+m
            if len(points)>2:
                assert 2*(y-x) > t-2*m and y-x>12
        for z in points[1:-1]:
            assert z%m==1
            if z<X:
                new.add(z)
    assert old.isdisjoint(new)
    for h in range(1,13):
        assert pairs(old,h)==pairs(old|new,h)
        assert pairs(old|lost,h)-pairs(old,h)<=2*len(lost)
    print(c,'removed, inserted, long gaps, resulting count',len(lost),len(new),forced,len(old|new))
for c in [Fraction(1),Fraction(9,8)]:
    run(c)
