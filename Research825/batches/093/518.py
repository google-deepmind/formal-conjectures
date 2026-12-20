"""Small Wieferich search and independent large-square cofactor exclusion."""
from math import isqrt, prod

def primes(N):
    sieve = bytearray([1])*(N+1)
    for i in range(2, N+1):
        if sieve[i]:
            yield i
            sieve[i*i::i] = bytes(len(range(i*i, N+1, i)))

W = [q for q in primes(10**6) if q>2 and pow(2,q-1,q*q)==1]
assert W == [1093,3511]
orders = [next(j for j in range(1,q) if pow(2,j,q)==1) for q in W]
assert orders == [364,1755]
print("518 small Wieferich primes and orders",list(zip(W,orders)))
ps=list(primes(10000))
mods = [r for r in ps if 3<=r<=97]
squares={r:{(x*x)%r for x in range(1,r)} for r in mods}
# Exact short-exponent control by division and multiplication
for p in ps:
    if p>61: break
    a=(1<<p)-1
    from sympy import factorint, isprime
    f=factorint(a)
    assert prod(f)==a and all(q < 2**64 and isprime(q) for q in f)
print('518 squarefree through exponent 61')
cases=survivors=0
for p in ps[1:]:
    N=(1<<p)-1
    # m=1+2kp=7 mod 8, k=3p mod 4
    first=3*p%4
    residual={r:{(N%r)*t%r for t in squares[r]} for r in mods}
    allowed={r:{k for k in range(r) if (1+2*k*p)%r in residual[r]}
             for r in mods}
    for k in range(first,4097,4):
        cases+=1
        if not all(k%r in allowed[r] for r in mods):
            continue
        survivors+=1
        m=1+2*k*p
        u,v=divmod(N,m)
        assert v or isqrt(u)**2!=u or u<=97**2
print("518 cofactor filter, candidates and modular survivors",cases,survivors)
