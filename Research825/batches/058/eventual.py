"""ID 343. Square-tile sums and exact test of Watanabe v1 (112)."""
from fractions import Fraction as F
from math import isqrt

N=4096
P=bytearray([1])*(N*N+1)
P[:2]=bytes(2)
for p in range(2,N+1):
    if P[p]:
        P[p*p::p]=bytes((N*N-p*p)//p+1)
outer=[n for n in range(2,N+1) if P[n]]
pi=0
last=0
W=F(1)
bad=[]
for i,p in enumerate(outer,1):
    W*=F(p-1,p)
    pi+=P.count(1,last,p*p+1)
    last=p*p+1
    if abs(W*p*p-pi)>2*i:
        bad.append(p)
        if len(bad)==1:
            print("343 first failure at prime square: p,pi(p^2),E,floor(pi*)",p,pi,2*i,int(W*p*p))
print("343 (112) failure count / total",len(bad),len(outer))

for X in [128,256,512,1024,2048]:
    cells=[(p,q) for p,q in zip(outer,outer[1:]) if X<=p<2*X and q<2*X]
    # An artificial tile threshold H for nonvacuous charging tests.
    H=X//(X.bit_length()-1)
    low=weight=total=fail=0
    for p,q in cells:
        tiles=[P.count(1,j*j+1,j*j+j+1) for j in range(p,q)]
        h=q-p
        count=P.count(1,p*p+1,q*q)
        assert count>=sum(tiles)
        fail+=int(count<4)
        if p%7==1:
            # Synthetic damage to test the bound even in sparse cells.
            tiles=[0]*h
            count=0
        poor=sum(t<=H for t in tiles)
        assert count>=(h-poor)*(H+1)
        if 2*count<h*(H+1):
            weight+=h
        low+=poor
        total+=h
    assert weight<=2*low
    print("343 X, cells, tiles, damaged poor, damaged weight, actual violations",X,len(cells),total,low,weight,fail)

# Independent check by exact inclusion-exclusion using the Legendre recurrence.
from functools import cache
@cache
def phi(n,a):
    if n==0 or a==0:
        return n
    return phi(n,a-1)-phi(n//outer[a-1],a-1)

assert bad[0]==347 and outer[68]==347
assert phi(347**2,69)+69-1==11335
w=F(347**2)
for r in outer[:69]:
    w*=F(r-1,r)
assert 11482 < w < 11483
