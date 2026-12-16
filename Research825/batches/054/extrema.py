"""ID 324. Sharp bounds for each fixed exponent, checked on finite supports."""
from fractions import Fraction as F
from math import prod,isqrt
from itertools import combinations

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

primes=[n for n in range(3,60,2) if prime(n)]
def weight(p,m):
    return p-2 if m%p==0 else p*p-p-1

def factor(D,m):
    return 1-F((-1)**len(D),prod(weight(p,m) for p in D))

def test(m):
    byclass=[sorted((weight(p,m),p) for p in primes if p%4==j) for j in (1,3)]
    A,B=byclass
    # Compare against a certified lower bound on omitted weights.
    assert m<61 and max(A[1][0],B[1][0])<61*60-1
    lo=1-F(1,min(A[0][0]*A[1][0],B[0][0]*B[1][0]))
    hi=1+F(1,A[0][0])
    vals=[factor(D,m) for k in range(1,6) for D in combinations(primes,k) if prod(D)%4==1]
    assert (lo,hi)==(min(vals),max(vals))
    assert F(4,5)<=lo<1<hi<=F(4,3)
    return len(vals),lo,hi

for m in range(3,60,2):
    result=test(m)
    if m in [3,5,21,35]:
        print("324",m,*result)

# Direct enumeration of local character averages in the two cases.
for p in primes:
    for m in (1,p):
        signs=[1 if pow(x,(p-1)//2,p)==1 else -1
               for x in range(1,p) for y in range(1 if m==p else p)
               if (x,y)!=(1,0)]
        assert len(signs)==weight(p,m) and sum(signs)==-1

# Test actual orders including ramified primes, for both global endpoints.
for b,m in [(5,5),(21,21)]:
    hit=total=0
    for p in range(2,20001):
        if not prime(p):
            continue
        total+=1
        a=pow(b,m,p)
        if a and all(pow(a,(p-1)//q,p)!=1 for q in range(2,p) if (p-1)%q==0 and prime(q)):
            hit+=1
    print("324 empirical",b,m,hit,total)
