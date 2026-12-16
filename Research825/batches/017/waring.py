"""Small strict Waring layers and exact counting obstructions, 090 and 091."""
from itertools import product, combinations_with_replacement
from math import comb, factorial, gcd, isqrt

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return tuple(x%p for x in c)

def powers(p,k,e):
    S=set()
    for f in product(range(p),repeat=e+1):
        a=(1,)
        for _ in range(k):
            a=mul(a,f,p)
        S.add(a)
    assert len(S)==1+(p**(e+1)-1)//gcd(k,p-1)
    return S

for e in range(1,5):
    p=3
    S=powers(3,2,e)
    triples={tuple(sum(c)%3 for c in zip(*seq)) for seq in combinations_with_replacement(S,3)}
    missing=sum(1 for f in product(range(3),repeat=2*e+1) if any(f[-2:]) and f not in triples)
    print("090 e, missing strict three-square targets",e,missing)
    assert bool(missing)==(e==2)

pairs=[(k,p) for k in range(2,101) for p in range(k+1,2*k)
       if all(p%d for d in range(2,isqrt(p)+1))]
good=0
for k,p in pairs:
    g=gcd(k,p-1)
    if factorial(k)*g**k>p**(k-1):
        good+=1
        e=1
        # Find a finite layer for which counting excludes k summands.
        while comb(k+(p**(e+1)-1)//g,k)>=p**(k*e+1)-p**(k*(e-1)+1):
            e+=1
        assert e<=10
print("090 pairs, asymptotic orbit obstructions",len(pairs),good)

def add(A,B,p):
    return {tuple((x+y)%p for x,y in zip(a,b)) for a in A for b in B}

for p,k in [(3,2),(5,3),(5,4),(7,4)]:
    A=powers(p,k,1)
    q=p**(k+1)
    h=(p-1)//gcd(k,p-1)
    S=A
    sizes=[len(S)]
    while len(S)<q:
        S=add(S,A,p)
        sizes.append(len(S))
        assert len(sizes)<=k*(k+1)
    checks=0
    for m,s in enumerate(sizes,1):
        for t in range(2,11):
            if (q-s)**t < h**(t-2)*s**t:
                assert t*m>=len(sizes)
                checks+=1
    print("091 p,k,e=1 sizes, sufficient inequalities",p,k,sizes,checks)

# Coefficient vectors modulo the diagonal, for the affine case k=p-1.
for p in (3,5,7):
    maximum=max(min(sum((a+t)%p for a in c) for t in range(p))
                for c in combinations_with_replacement(range(p),p+1))
    assert 2*maximum==p*(p-1)
    print("091 p, affine worst length",p,maximum)
for C in (1,2,3,7):
    p=101
    s=C*(p-1)
    e=(p*(p-1)//2-1)//s
    assert e>=2
    assert all(sum((u-r)%p for r in range(p))>u*e for u in range(s+1))
    assert all((t + pow(t,e*(p-1),p)-pow(t,(e-1)*(p-1),p))%p==t for t in range(p))
    print("091 p, C, last excluded e by affine zero counting, target degree",p,C,e,e*(p-1))
