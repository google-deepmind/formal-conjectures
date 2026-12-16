"""ID 327. Exact local factors, collisions, and simultaneous prime values."""
from math import isqrt
from fractions import Fraction

N=5000
k=4
shifts=[9**i for i in range(k)]
primes=[n for n in range(2,N) if all(n%d for d in range(2,isqrt(n)+1))]
C=Fraction(1)
bad=[]
for p in primes:
    omega=sum(any((n*n+c)%p==0 for c in shifts) for n in range(p))
    assert omega<p
    if omega!=(2*k if p%4==1 else 0):
        bad.append((p,omega))
    C*=Fraction((p-omega)*p**(k-1),(p-1)**k)
assert bad==[(2,1),(3,1),(5,4),(13,6)]
print("327 deviations under",N,bad)
print("327 floor(10^10 times ordered product)",C*10**10//1)

def prime(n):
    assert n<N**2
    return n>=2 and all(n%d for d in primes if d*d<=n)
hits=[n for n in range(N) if all(prime(n*n+c) for c in shifts)]
assert hits==[10,2330]
print("327 simultaneous inputs",hits)
# Target uses n=0 and natAbs. A positive-input-only shortcut changes this count.
assert [n for n in range(7) if prime(abs(n-5))]==[0,2,3]
