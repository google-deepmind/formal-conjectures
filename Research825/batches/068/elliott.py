"""ID 390. Exact two-prime lifting test with endpoints and normalizations."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt

x, X, Q = 65537, 8192, 16
sieve = bytearray([1])*(x+1)
sieve[:2] = bytes(2)
for p in range(2,isqrt(x)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((x-p*p)//p+1)
P = [p for p,t in enumerate(sieve) if t]
assert P[-1]==x

@lru_cache(None)
def error(q,drop=0):
    counts=[0]*q
    for p in P:
        counts[p%q]+=1
    units=[counts[i] for i in range(q) if gcd(i,q)==1]
    b=len(units)
    assert sum(units)==len(P)-sum(q%p==0 for p in P if p<=q)
    return F(sorted((abs(b*v-len(P)) for v in units),reverse=True)[drop], b)

def show(z):
    return int(1000*z)

assert error(1)==0 and error(2)==1
multiplicity = Counter()
lhs=rhs=F(0)
witnesses=[]
drop=isqrt(x//X)
assert drop==2
for q in range(1,Q+1):
    A=[p for p in P if X<4*q*p*p and q*p*p<=X and q%p]
    pairs=list(combinations(A,2))
    assert pairs
    subtotal=F(0)
    for r,s in pairs:
        m=q*r*s
        assert X<4*m<=4*X
        multiplicity[m]+=1
        e=error(m,drop)
        assert error(m) <= max(F(x,m)+1,F(len(P),sum(gcd(j,m)==1 for j in range(m))))
        bound=(r-1)*(s-1)*e + drop*error(m)
        assert error(q)<=bound+2
        subtotal+=bound
        # Exact projection, including the two lost primes.
        direct=Counter(p%q for p in P if gcd(p,q)==1)
        projected=Counter(p%q for p in P if gcd(p,m)==1)
        assert direct-projected==Counter([r%q,s%q])
        assert not projected-direct
    lhs+=error(q)
    rhs+=2+subtotal/len(pairs)
    witnesses.append(len(pairs))
print('pi',len(P),'moduli',len(multiplicity),'lifts',sum(witnesses),
      'multiplicity',max(multiplicity.values()),'fewest lifts',min(witnesses))
print('floors of 1000 times exact LHS and averaged RHS',show(lhs),show(rhs))

# Dropping the correction for primes dividing the lift is invalid.
def test19(q):
    counts=[sum(p%q==i for p in P if p<=19) for i in range(q) if gcd(i,q)==1]
    return max(abs(v-F(8,len(counts))) for v in counts)
assert test19(9)==F(2,3) and test19(18)==F(1,3)
