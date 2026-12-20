"""One-sided certificate conditional on the published pi(10^19) and sign interval."""
from fractions import Fraction as F
from math import gcd,isqrt,factorial

def log_lo(x):
    return sum(2*F(x-1,x+1)**i/i for i in range(1,241,2))

X=10**19
C=234057667276344607
r=F((19*log_lo(10)*10**21)//1,10**21)
a,b=F(1),F(0)
for k in range(1,161):
    a*=r/k
    b+=a/k
gap=b//1-C
assert gap==99877770
end=X+5_000_000_000
assert sum(F(44)**k/factorial(k) for k in range(101))>end
wheel=3*5*7*11*13
pattern=bytes(gcd(X+2*j+1,wheel)==1 for j in range(wheel))
limit=1000000
f=bytearray([1])*(limit+1)
for p in range(2,isqrt(limit)+1):
    if f[p]: f[p*p::p]=bytes((limit-p*p)//p+1)
primes=[p for p in range(17,limit+1,2) if f[p]]
assert len(primes)==78492
count=0
worst=gap
size=wheel*800
for i in range(0,(end-X)//2,size):
    first=X+2*i+1
    n=min(size,(end-X)//2-i)
    block=bytearray(pattern*800)
    if n<size:del block[n:]
    for p in primes:
        start=(-first*((p+1)//2))%p
        if start<n:block[start::p]=bytes((n-1-start)//p+1)
    count+=block.count(1)
    worst=min(worst,gap+2*i//44-count)
    assert worst>0
print(601,'endpoint',end,'odd survivors',count,'certified gap larger than',worst)
