"""Parity and small-divisor collisions, using exact integers only."""
from math import gcd, isqrt

def prime(z):
    return z>1 and all(z%d for d in range(2,isqrt(z)+1))

def lift(n,j):
    D=n*n+1
    x,y=1,0
    for _ in range(j):
        x,y=n*x+D*y,x+n*y
    assert x>n and y>1 and x%2==0 and x*x+1==D*y*y
    return x,y

tests=0
for n in range(2,202,2):
    for j in range(3,98,2):
        if not prime(j) or (n*n+1)%j==0:
            continue
        x,y=lift(n,j)
        assert all(y%p for p in range(2,2*j-1))
        tests+=1
print("547 lifts tested",tests)
x,y=lift(2,97)
print("547 seed 2 exponent 97, x digits",len(str(x)),"gcd with seed norm",gcd(5,y))

bound=10000
ps=[p for p in range(5,bound+1,4) if prime(p)]
odd_sign=prime_hits=0
false_hits=[]
for n in range(2,bound+1,2):
    z=n*n+1
    factors=[]
    for p in ps:
        if p*p>z:break
        while z%p==0:
            factors.append(p)
            z//=p
    if z>1:factors.append(z)
    if len(factors)%2:
        odd_sign+=1
        if len(factors)==1:
            prime_hits+=1
        else:
            assert factors[0]**3<=n*n+1
            false_hits.append((n,factors))
print("547 through",bound,"negative sign, primes, false positives",odd_sign,prime_hits,len(false_hits))
print("547 first composite squarefree negative sign",next(t for t in false_hits if len(set(t[1]))==len(t[1])))
