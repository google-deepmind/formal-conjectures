"""Strict endpoints and exact triangular weights. No floating point logarithms."""
from math import isqrt

def is_mp(p):
    if p<2 or any(p%k==0 for k in range(2,isqrt(p)+1)):
        return False
    if p==2:
        return True
    s,m=4,(1<<p)-1
    for _ in range(p-2):
        t=s*s-2
        s=(t & m)+(t>>p)
        if s>=m: s-=m
    return s==0

hits=[p for p in range(4096) if is_mp(p)]
assert hits==[2,3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217]
a=0
for n in range(1,13):
    c=sum(p<2**n for p in hits)
    a+=c
    assert a==sum(max(0,n-p.bit_length()+1) for p in hits)
    print("516 n, C(2^n), A(n), denominator for normalized A",n,c,a,n*(n+1)//2)
# Obstruction to replacing convergence by checking only a lacunary subsequence.
for j in range(2,12):
    u=2**j
    # toy counts jump after each power of two and stay flat until the next jump
    f=lambda t: 1<<(t.bit_length()-1)
    assert f(u)==u and f(2*u-1)==u
