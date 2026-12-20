"""Small CRT certificates and exhaustive checks of the exponent obstruction."""
from math import gcd,isqrt
primes=[n for n in range(2,2400) if all(n%d for d in range(2,isqrt(n)+1))]
P=1
for i,p in enumerate(primes[:300],1):
    P*=p
    if i>=2: assert (P+1)%4==3 and (P-1)%3==2
    for r in primes[1:i]:
        assert P%(r*r)!=0
        for sign in (-1,1):
            # All lifts of sign mod r give sign mod r^2 after exponentiation.
            assert pow(sign+r,r,r*r)==sign%(r*r)
    if 2<=i<=10:
        for sign in [-1,1]:
            n=P+sign
            factors=[]
            t=n
            for d in range(2,isqrt(n)+1):
                if t%d==0:
                    power=1
                    while t%d==0:
                        t//=d
                        power*=d
                    factors.append(power)
            if t>1:factors.append(t)
            assert all(q>p for q in factors)
            L={0}
            for q in factors:
                e=(n//q)*pow(n//q,-1,q)
                L|={(x+e)%n for x in L}
            assert all(x*x%n==x for x in L) and len(L)==2**len(factors)
            assert (len(L)==2)==all(n%d for d in range(2,isqrt(n)+1))
            if n<100000:assert {x for x in range(n) if x*x%n==x}==L
            print("549 index,sign,idempotents",i,sign,len(L))
