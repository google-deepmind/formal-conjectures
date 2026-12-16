"""316. Integer Euler-family rigidity and congruence obstruction."""
from math import gcd,isqrt,lcm


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def sigma(n):
    return sum(i+(n//i if i*i<n else 0) for i in range(1,isqrt(n)+1) if n%i==0)


def triple(a,t):
    u=(1<<a)*((1<<t)+1)
    v=u<<t
    return u-1,v-1,u*v-1


good=[]
for n in range(2,12):
    for a in range(1,n):
        p,q,r=triple(a,n-a)
        e=sigma(p*q)-(p+1)*(q+1)
        f=sigma(r)-(r+1)
        assert e>=0 and f>=0
        assert (e==0)==(prime(p) and prime(q))
        assert (f==0)==prime(r)
        assert e==0 or e*e>=p*p*q
        assert f==0 or f*f>=r
        m=2**n*p*q
        b=2**n*r
        assert (m+b)==(2**(n+1)-1)*(r+1)
        if max(e,f)**2<r:
            good.append((a,n))
assert good==[(1,2),(3,4),(6,7),(1,8)]
print("316 (a,n) through n=11",good)

period=720720
S=[p for p in range(3,10_000,2) if prime(p) and pow(2,period,p)==1]
left=bytearray([1])*period
for p in S:
    y=2
    d=1
    while y!=1:
        y=(y*2)%p
        d+=1
    assert period%d==0
    for a in range(d):
        if (3*y-1)*(6*y-1)*(18*y*y-1)%p==0:
            left[a::d]=bytes(period//d)
        y=y*2%p
assert left[-2]
print("316 Thabit primes tested, surviving classes, period",len(S),sum(left),period)

# A small exact demonstration with all three outputs composite.
Y=7
primes=[p for p in range(3,Y+1) if prime(p)]
L=lcm(*(p-1 for p in primes))
u=triple(L-2,1)
assert all(gcd(v,p)==1 for v in u for p in primes)
def factor(n):
    return next((d for d in range(2,isqrt(n)+1) if n%d==0),n)


divisors=[factor(v) for v in u]
L2=lcm(L,*(v-1 for v in divisors))
assert all(d>Y and prime(d) and pow(2,L2,d)==1 for d in divisors)
for i,d in enumerate(divisors):
    z=pow(2,L-2+L2,d)
    assert (3*z-1,6*z-1,18*z*z-1)[i]%d==0
print("316 all composite at a=10 mod",L2,"above 10, divisors",divisors)
