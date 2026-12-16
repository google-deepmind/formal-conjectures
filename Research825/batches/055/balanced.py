"""325. Integer endpoint and local factor checks."""
from fractions import Fraction as F
from math import isqrt,prod

N=2**20
P=bytearray([1])*(N+1)
P[:2]=bytes(2)
for i in range(2,isqrt(N)+1):
    if P[i]:
        P[i*i::i]=bytes((N-i*i)//i+1)
A=[i for i,f in enumerate(P) if f]
B=[]
for j,(a,b,c) in enumerate(zip(A,A[1:],A[2:])):
    hit=P[(a+c)//2]
    assert hit == (j==0 or a+c==2*b)
    if hit and j:
        assert j==1 or (b-a)%6==0
        B.append((a,b-a))
print("325 primes, positive-index hits, largest step",len(A),len(B),max(d for a,d in B))
for d in (6,12,30,60):
    items=[x for x in A if x+2*d<=N and P[x+d] and P[x+2*d]]
    consecutive={x for x in items if sum(P[x:x+2*d+1])==3}
    assert consecutive=={x for x,h in B if h==d}
    print("325 step, triples, consecutive",d,len(items),len(consecutive))
assert all(P[x] for x in (5,11,17,7))
H=10000
R=[p for p in A if 3<p<=H]
vals=[F(1)]*(H+1)
g=[F(1)]*(H+1)
for p in R:
    for m in range(p,H+1,p):
        vals[m]*=F(p-1,p-3)
        g[m]*=F(2,p-3)
        if m%(p*p)==0:
            g[m]=0
for m in range(1,H+1):
    if m%2==0 or m%3==0:
        g[m]=0
assert sum(vals[1:])==sum(g[m]*(H//m) for m in range(1,H+1))
triple=9*prod(F(p*p*(p-3),(p-1)**3) for p in R)
twin=F(3,4)*prod(1-F(1,(p-1)**2) for p in R)
assert triple*prod(1+F(2,p*(p-3)) for p in R)==12*twin
print("325 floor(10^6 * mean ratio)",10**6*sum(vals[1:])//H)
