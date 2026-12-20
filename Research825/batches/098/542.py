"""ID 542, deterministic order certificates and a hostile residue class."""
from math import gcd,isqrt,lcm
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def check(a,b):
    n=(2**a)*(3**b)+1
    if n==2:return True
    if n%2==0:return False
    need={r for r in (2,3) if (n-1)%r==0}
    for w in range(2,min(n,256)):
        if pow(w,n-1,n)!=1:
            return False
        for r in tuple(need):
            if gcd(pow(w,(n-1)//r,n)-1,n)==1:
                need.remove(r)
        if not need:return True
    raise AssertionError((a,b))
hits=[]
for a in range(121):
    for b in range(121):
        result=check(a,b)
        if max(a,b)<=9:
            assert result==prime((2**a)*(3**b)+1)
        if result:
            if a+b:
                g=gcd(a,b)
                assert a>0 and not (g & (g-1))
            hits.append((a,b))
print('542 square hits, axes, interior, last by size',len(hits),sum(a*b==0 for a,b in hits),
      sum(a*b>0 for a,b in hits),max(hits,key=lambda t:2**t[0]*3**t[1]))
primes=[q for q in range(5,5001) if prime(q)]
def divides(t,q):
    return (2*pow(6,t,q)+1)%q==0
for t in range(10,20001):
    if any(divides(t,q) for q in primes if q<=101):continue
    factors=[q for q in primes if divides(t,q)]
    if len(factors)>=5:break
else:raise AssertionError
D=lcm(*(q-1 for q in primes if q<=101 or q in factors))
assert min(factors)>101 and len(factors)>=5
for j in range(5):
    u=t+j*D
    assert [q for q in primes if (q<=101 or q in factors) and divides(u,q)]==factors
    assert gcd(u,u+1)==1 and 2*6**10+1>max(factors)
print('542 ray start, period, forced prime divisors',t,D,factors)
