"""Direct trial division in the small range. Modular arithmetic elsewhere."""
import sys
sys.setrecursionlimit(3000)
from math import gcd,isqrt
def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
def pair(n, N):
    if n == 0: return 0,1
    a,b=pair(n//2,N)
    c,d=a*(2*b-a)%N,(a*a+b*b)%N
    return (d,(c+d)%N) if n%2 else (c,d)
F=[0,1]
for n in range(2,2001):
    F.append(F[-2]+F[-1])
indices=[]
for n in range(94):
    if n>4 and not prime(n):
        d=next(i for i in range(3,n) if n%i==0)
        assert 1<F[d]<F[n] and F[n]%F[d]==0
    elif (prime(F[n]) if n < 7 else all(F[n]%d for k in range(2*n,isqrt(F[n])+2,2*n) for d in (k-1,k+1))):
        indices.append(n)
assert indices==[3,4,5,7,11,13,17,23,29,43,47,83]
print("426 proved by trial division and proper divisors through 93",indices)
def chi(n):
    return (0,1,-1,-1,1)[n%5]
P=[p for p in range(7,2001) if prime(p)]
assert all(gcd(F[p],F[q])==1 for p in P for q in P if p<q)
hits=[]
for p in P:
    x=F[p]
    assert x%p==chi(p)%p and chi(x)==chi(p)
    assert pair(x-chi(x),x)[0]==0
    if pow(2,x-1,x)!=1:
        hits.append(p)
assert 19 in hits and F[19]==37*113
print("427 automatic Fibonacci congruences",len(P),"base-two composite witnesses",len(hits))
print("427 no inference of primality from remaining indices",sorted(set(P)-set(hits)))
