"""Independent cell classification, including deletion controls."""
from math import isqrt
def b(k):
    return k*k//4
N=3000
M=b(2*N+1)
s=bytearray([1])*(M+1)
s[:2]=bytes(2)
for p in range(2,isqrt(M)+1):
    if s[p]:
        s[p*p::p]=bytes((M-p*p)//p+1)
def scan(missing):
    old=2
    jumps=[]
    for p in range(3,M,2):
        if s[p]:
            k=isqrt(4*p)
            assert b(k)<p<b(k+1)
            if k in missing:
                continue
            assert k>=old
            jumps.extend(range(old+1,k))
            old=k
    jumps.extend(range(old+1,2*N+1))
    assert jumps==sorted(missing)
    print("534 omitted cells recovered",jumps)
scan(set())
scan({3,6,197,198,199,2*N})
