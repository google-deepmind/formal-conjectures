"""Small-divisor shape filter for composite Kummer numbers. Python 3."""
from math import isqrt
from bisect import bisect_right
def sieve(m):
    s=bytearray([1])*(m+1)
    s[:2]=bytes(2)
    for i in range(2,isqrt(m)+1):
        if s[i]:s[i*i::i]=bytes((m-i*i)//i+1)
    return [i for i in range(m+1) if s[i]]
def v2(k):
    return (k&-k).bit_length()-1
pr=sieve(2000)
window=sieve(pr[199]**2)
P=1
hits=[]
filtered=[]
examples=[]
for n,p in enumerate(pr[:200],1):
    P*=p
    if n<4:continue
    M=P-1
    assert M>p*p
    h=v2(M-1)
    small=[q for q in window[n:bisect_right(window,p*p)] if M%q==0]
    if not small:continue
    hits.append(n)
    bad=[q for q in small if (M-1)%(q-1) or v2(q-1)!=h]
    if not bad:continue
    filtered.append(n)
    for a in pr:
        assert a<=p
        sign=(1 if M%8==1 else -1) if a==2 else (1 if a%4==1 else -1)
        if pow(a,(M-1)//2,M)!=sign%M:
            if len(examples)<5:examples.append((n,p,bad[0],a))
            break
    else: raise AssertionError
print("553 4..200, small divisor indices, violations, survivors",len(hits),len(filtered),sorted(set(hits)-set(filtered)))
print("553 n,p,q,witness",examples)
