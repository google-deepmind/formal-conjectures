"""Finite energy checks for 084. Run with stock Python 3.10+."""
from collections import Counter
from itertools import combinations
from math import prod, isqrt

def test(A):
    n=len(A)
    r=Counter(a-b for a in A for b in A)
    sums=Counter(a+b for a in A for b in A)
    M=len(sums)
    energy=sum(v*v for v in r.values())
    assert energy==sum(v*v for v in sums.values()) and energy*M>=n**4
    T,z=max((sum(r[a-b] for a in A),b) for b in A)
    assert T*n>=energy and T*M>=n**3
    g={a:r[a-z] for a in A}
    f=Counter()
    for a in A:
        for b in A:
            f[a+b]+=g[a]*g[b]
    assert sum(f.values())==T**2
    moment=sum(v*v for v in f.values())
    assert moment*M>=T**4 and moment*M**5>=n**12
    return M,T,moment,r

for n in range(2,7):
    results=[(test(A)[0],A) for A in combinations([i*i for i in range(18)],n)]
    print("084 n, subsets tested, minimum and witness",n,len(results),min(results))

P=[p for p in range(3,128,2) if all(p%i for i in range(2,isqrt(p)+1))]
L=prod(P)
for n in [32,64,128]:
    A=[i*i for i in range(n)]
    M,T,moment,r=test(A)
    B=[(1+L*i)**2 for i in range(n)]
    C=[L*L*x for x in A]
    assert test(C)[:3]==(M,T,moment)
    U,_,_,s=test(B)
    assert U==n*(n+1)//2 and all(x%L==0 for x in s)
    weights=sorted((r[m]*prod(p for p in P if m%p==0),m) for m in r if m>0)
    print("084 n, M, T, weighted moment numerator, max multiplicity times prime product, shifted M",n,M,T,moment,weights[-1],U)
