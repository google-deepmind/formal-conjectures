"""Finite admissibility, parity-code distances and integer separation. No floating point."""
from collections import Counter
from itertools import combinations

def window(m,L):
    w=0
    z=m
    for i in range(L):
        w|=(z&1)<<i
        z=(3*z+1)//2
    return w

def viable(w,L):
    a=0
    b=1
    for i in reversed(range(L)):
        a,b=2*a+((w>>i)&1)*b,3*b
        if 2*a>=b:return False
    return True

def interval(m,L):
    # m_t / (3/2)^t <= y < (m_t + 1/2)/(3/2)^t
    lo,hi=2*m,2*m+1
    z=m
    for i in range(1,L+1):
        z=(3*z+1)//2
        lo=max(3*lo,(2*z)<<i)
        hi=min(3*hi,(2*z+1)<<i)
        if lo>=hi:return False
    return True

def distances(S,L):
    hist=Counter()
    for (m,w),(n,v) in combinations(S,2):
        delta=n-m
        mask=w^v
        h=mask.bit_count()
        hist[h]+=1
        # The least disagreement is at the 2-adic order.
        assert (mask & -mask)==(delta & -delta)
        t=0
        for j in range(h+1):
            if t>L:break
            t=((delta+1)*3**t).bit_length()
        assert L<t
    return sorted(hist.items())[:3]

for L in (8,12,16,20,24):
    S=[]
    for m in range(1,65537):
        w=window(m,L)
        ok=viable(w,L)
        assert ok==interval(m,L)
        if ok:S.append((m,w))
    print('502',L,len(S),min(S)[0] if S else None)
    if L>=16:print('502 first distance bins',distances(S,L))

for L in (32,128,512):
    S=[(m,window(m,L)) for m in range(1,257)]
    print('502 unrestricted seeds',L,distances(S,L))
