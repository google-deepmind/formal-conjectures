"""Simultaneous obstruction near squares. No probabilistic primality calls."""
from math import gcd, isqrt

def cover(h):
    # Radicals are enough. Keep x divisible by every prime <= h.
    m = 1
    for p in range(2,h+1):
        if gcd(m,p)==1:
            m*=p
    d=m*m+1
    x=m*(1+d)
    for j in range(4):
        y=x+j*m*d
        assert h<y and 1<d<y*y+1 and (y*y+1)%d==0
        assert (y*y-1)%(y-1)==0 and y-1>1
        z=y*y
        for a in range(2,h+1):
            g=gcd(m,a)
            assert 1<g<z-a and (z+a)%g==(z-a)%g==0
    assert x < 2**(12*h+1)
    print("532 h, x bits",h,x.bit_length())
for h in (2,10,100,1000,2000):
    cover(h)

for x in range(2, 4001):
    for a in range(1,x):
        if gcd(a,x) != 1 or (x>2 and isqrt(a)**2 == a):
            continue
        n = x*x-a
        if all(n%p for p in range(2,isqrt(n)+1)):
            assert x*(x-1)<n<x*x
            break
    else:
        raise AssertionError(x)
print("532 left filtered trial division through 4000")
