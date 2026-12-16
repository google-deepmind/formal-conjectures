"""Finite list of sufficient divisibility tests, with no bound on the pair."""
from math import isqrt, lcm, prod
from fractions import Fraction as F

def prime(r):
    return r >= 2 and all(r % t for t in range(2, isqrt(r)+1))

def order(r):
    return next(d for d in range(1, r) if pow(2,d,r)==1)

def abundant(rs,d):
    T=prod(F(p*p+p+1,p*p) for p in rs)
    return T > 1+F(2**(d-1),2**d-1)

pool={r:order(r) for r in range(3,5000,2) if prime(r) and r%8 in (5,7)}
assert all(all((x*x+2)%r for x in range(r)) for r in pool)
minimal={}
for d in range(3,10001):
    if any(d%k==0 for k in minimal):
        continue
    rs=[r for r,o in pool.items() if d%o==0]
    if not abundant(rs,d):
        continue
    while abundant(rs[:-1],d):
        rs.pop()
    assert lcm(*(pool[r] for r in rs))==d
    minimal[d]=rs
    print(d,rs)
print("Moduli",len(minimal))
assert minimal=={12:[5,7,13]}
print("Exponents a from 1 to 9999 excluded",sum(any(d%k==0 for k in minimal) for d in range(2,10001)))
