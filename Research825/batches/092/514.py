"""Odd primes through 100000. No probable-prime tests."""
from collections import Counter
from math import isqrt
N=10**5
B=6*N+1
P=bytearray([1])*(B+1)
P[:2]=bytes(2)
for i in range(2,isqrt(B)+1):
    if P[i]:P[i*i::i]=bytes((B-i*i)//i+1)

special={s for k in range((N+3).bit_length()) for s in
         (2**k+1,2**k-1,4**k+3,4**k-3) if 7<=s<=N and P[s]}
counts=Counter()
near=[]
for p in range(7,N+1,2):
    if not P[p]:continue
    q=2*p+1
    t=pow(2,p,q)
    assert bool(P[q])==(t in (1,q-1))
    if P[q]:
        assert p not in special
        assert t==(1 if p%4==3 else q-1)
        counts['Sophie M' if t==1 else 'Sophie W']+=1
    r=4*p+1
    assert pow(2,p,r) not in (1,r-1)
    s=6*p+1
    u=pow(2,p,s)
    assert not (u in (1,s-1)) or P[s]
    if P[s]:
        if u not in (1,s-1):
            if p not in special and not P[q]:near.append((p,s,u))
        elif p not in special and not P[q]:
            counts['extra M' if u==1 else 'extra W']+=1
print('514',dict(counts))
print('514 first insufficient prime multiplier',near[0])
