"""ID 393. Character counts, not ranks. Compare exact inversion with direct enumeration."""
from math import gcd,isqrt
from collections import Counter

N = 2**20
Q = 4*11*37
def symbol(a,p):
    x=pow(a,(p-1)//2,p)
    assert x in (1,p-1)
    return 1 if x==1 else -1

squares={p:{(x*x)%p for x in range(1,p)} for p in (11,37)}
def a_is_square(a,p):
    return a%p in squares[p]

def bits(d):
    x,y = symbol(d,11),symbol(d,37)
    assert x*y == (1 if (a_is_square(d,11)==a_is_square(d,37)) else -1)
    return x,y,x*y

allowed = [a for a in range(1,Q,4) if gcd(a,Q)==1]
assert sorted(Counter(map(bits,allowed)).values()) == [90]*4
mu=[1]*(isqrt(N)+1)
sq=bytearray([1])*(N+1)
for p in range(2,len(mu)):
    if all(p%q for q in range(2,isqrt(p)+1)):
        for t in range(p,len(mu),p):
            mu[t]*=-1
        for t in range(p*p,len(mu),p*p):
            mu[t]=0
        sq[p*p::p*p]=bytes(N//(p*p))

for H in (2**10,2**15,N):
    direct=Counter(d%Q for d in range(1,H+1,4) if sq[d] and gcd(d,Q)==1)
    inv=Counter()
    for m in range(1,isqrt(H)+1):
        if mu[m] and gcd(m,Q)==1:
            n=H//(m*m)
            for a in allowed:
                inv[a]+=mu[m]*((n+Q-(a*pow(m*m,-1,Q))%Q)//Q)
    assert inv == direct
    patterns=Counter()
    for d,count in direct.items():
        patterns[bits(d)]+=count
    print("393 H, total and signs",H,sum(patterns.values()),sorted(patterns.items()))
