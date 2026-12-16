"""ID 166. Local square class filters for integral Legendre parameters."""
from collections import Counter
from itertools import product


def factors(n):
    P=[]
    j=2
    while j*j<=n:
        if n%j==0:
            n//=j
            if n%j==0:
                return None
            P.append(j)
        j+=1
    if n>1:
        P.append(n)
    return P


def divisors(P):
    S=[1]
    for p in P:
        S+= [n*p for n in S]
    return S


def square(d,p):
    return pow(d,(p-1)//2,p)==1


def reps(t):
    if t%4!=2:
        return
    P,Q=factors(t//2),factors(t-1)
    if P is None or Q is None:
        return
    for a,b in product(divisors(P),divisors(Q)):
        if a%4!=1 or b%8 not in (1,(1-t)%8):
            continue
        if not all(square(a,q) for q in Q):
            continue
        if all(square(-b if a%p==0 else b,p) for p in P):
            yield a,b


counts=Counter()
examples={}
for t in range(2,10001,4):
    R=list(reps(t))
    if not R:
        continue
    size=len(R)
    r=size.bit_length()-1
    assert 2**r==size
    assert (1,1) in R
    # The extra dyadic Kummer representative has x = 5/4.
    assert 5*(5-4)*(5-4*t)%8==1
    counts[r]+=1
    examples.setdefault(r,(t,R))
print("166 upper bound frequency",sorted(counts.items()))
for r,(t,R) in sorted(examples.items()):
    print("166 first example",r,t,R[:8])
