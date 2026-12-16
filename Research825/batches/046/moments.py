"""ID 284. Rational tests for Laplace inversion. No numerical zeta values."""
from fractions import Fraction as F
from math import comb, isqrt, prod

def tail(n, k, r):
    # Coupled returns: binomial tail, its integral against dx/x.
    h = sum((F(1,j) for j in range(k,n+1)), F(0))
    if r == F(1,2):
        return F(sum(comb(n,j) for j in range(k,n+1)), 2**n), h
    return sum(comb(n,j)*r**j*(1-r)**(n-j) for j in range(k,n+1)), h

def bounds(n,r,a,b):
    p, ha = tail(n,a,r)
    q, hb = tail(n,b,r)
    return hb-q*ha/p, ha/p

# log 2 = 2 atanh(1/3), enclose the positive tail geometrically.
lo = 2*sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(32))
hi = lo + F(9,4*65*3**65)
last=2
for n in [32,128,512,2048]:
    h=isqrt(n*n.bit_length()//4)
    a,b=n//2-h,n//2+h
    l,u=bounds(n,F(1,2),a,b)
    assert l < lo < hi < u and u-l < last
    last = u-l
    print('284 n,a,b and enclosure scaled by 10^6',n,a,b,l*10**6//1,-(-u*10**6//1))

# Check integrals from monomial coefficients, including the alternating signs.
for n in range(2,31):
    for k in range(1,n+1):
        cs=[(-1)**(j-k)*comb(n,j)*comb(j-1,k-1) for j in range(k,n+1)]
        for r in [F(1,4),F(1,3),F(1,2),F(2,3)]:
            p,h=tail(n,k,r)
            assert sum(v*r**j for j,v in enumerate(cs,k)) == p
            assert sum(F(v,j) for j,v in enumerate(cs,k)) == h
            assert sum(cs)==1
print('284 exact polynomial and integral checks',4*sum(range(2,31)))

# Error amplification for the interpolation at z=3 and nested nodes.
def b(a,z):
    return (z-a)/(z+a-1)
for m in (2,4,8,16,32):
    nodes=[1+F(1,2**i) for i in range(1,m+1)]
    amp=sum(1/prod(abs(b(a,z)) for a in nodes if a!=z) for z in nodes)
    factor=prod(b(a,F(3)) for a in nodes)
    assert 0<factor<F(2,3)**m
    print('284 probes, residual upper millionths, floor log2 amplification',
          m,-(-factor*10**6//1),(amp//1).bit_length()-1)
