"""Finite models for local ID 548. Python 3.8 or later."""
from math import gcd,isqrt,prod
from itertools import count
N=10**6
M=N+100
omega=bytearray(M+1)
for p in range(2,M+1):
    if omega[p]:continue
    q=p
    while q<=M:
        for i in range(q,M+1,q):
            omega[i]+=1
        q*=p
P=[i for i in range(2,M+1) if omega[i]==1]
direct={p for p,q,r in zip(P,P[1:],P[2:]) if p<=N and r-p==6}
A={p for p in P if p<=N and omega[p+2]==omega[p+6]==1}
B={p for p in P if p<=N and omega[p+4]==omega[p+6]==1}
assert not A&B and direct==A|B
twins={p for p in P if p<=N and omega[p+2]==1}
assert A|{p+4 for p in B if p+4<=N}<=twins
print("548 starts by pattern and twin starts",len(A),len(B),len(twins))
for H,primes in [((0,2,6),A),((0,4,6),B)]:
    # Count primitive rough triples and the subcases of bounded Omega.
    totals=[0]*8
    for p in range(100,N+1):
        if gcd(p*(p+H[1])*(p+6),2*3*5*7*11*13)!=1:continue
        k=omega[p]+omega[p+H[1]]+omega[p+6]
        if k<=7:totals[k]+=1
    assert totals[3]==sum(p>=100 for p in primes)
    print("548 pattern, counts Omega 3..7",H,totals[3:])
    # CRT construction for an asymmetric residue class for each orientation.
    lo,hi=-20,26
    a=11 if H[1]==2 else 7
    m=30
    assert gcd(prod(a+h for h in H),m)==1
    F=[j for j in range(lo,hi+1) if j not in H]
    R=[q for q in P if q>hi-lo][:len(F)]
    for j,q in zip(F,R):
        d=q**8
        a+=m*((-j-a)*pow(m,-1,d)%d)
        m*=d
    assert 0<=a<m and gcd(prod(a+h for h in H),m)==1
    assert all((a+j)%q**8==0 for j,q in zip(F,R))
    assert all(any(all((x+h)%q for h in H) for x in range(q)) for q in [2,3,5,7])
    print("548 isolated-class exterior offsets and modulus bits",len(F),m.bit_length())
