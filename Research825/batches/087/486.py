"""ID 486. Greedy CRT covers and explicit representations in covered classes."""
from math import isqrt
from collections import Counter

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def cover(x,y):
    ps=[r for r in range(3,x+1) if prime(r)]
    shifts={v for p in range(2,y+1) if prime(p) for v in (p,2*p)}
    S=shifts.copy()
    a,M=1,2
    for r in ps:
        freq=Counter(v%r for v in S)
        c=max(range(r),key=lambda j:freq[j])
        assert r*freq[c]>=len(S)
        a+=M*((c-a)*pow(M,-1,r)%r)
        M*=r
        S={v for v in S if v%r!=c}
    if S:
        return None
    assert a%2==1 and 0<=a<M
    assert all(any((a-v)%r==0 for r in ps) for v in shifts)
    return a,M

for x in (11,13,17,19,23,29,31):
    # Find the first failing cutoff of this specific greedy algorithm.
    y=2
    while cover(x,y+1):
        y+=1
    a,M=cover(x,y)
    n=a+M
    assert n>2*y+2*x
    for p in range(2,y+1):
        if prime(p):
            assert not prime(n-2*p)
            assert p==2 or not prime((n-p)//2)
    q=next(q for q in range(y+1,(n-1)//2+1) if prime(q) and prime(n-2*q))
    p=n-2*q
    assert p>y and q>y and p+2*q==n
    print("486 x, threshold, n, p, q",x,y,n,p,q)

for x in (100,1000,10000):
    y=2*x
    v=cover(x,y)
    assert v
    print("486 x, covered threshold, modulus bits",x,y,v[1].bit_length())

limit=100000
P=[p for p in range(2,limit) if prime(p)]
S=set(P)
hist=[]
for n in range(7,limit,2):
    q=next(q for q in P if n-2*q in S)
    p=next(p for p in P if (n-p)%2==0 and (n-p)//2 in S)
    hist.append((min(p,q),n,p,q))
print('486 scanned, maximum minimum, last attaining n, separate p and q minima',
      len(hist),*max(hist))
