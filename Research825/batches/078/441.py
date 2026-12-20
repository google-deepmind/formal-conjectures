"""Goormaghtigh. Integer discriminants and a rational binomial-tail bound."""
from math import comb,isqrt,lcm
from fractions import Fraction

def C(j):
    return Fraction(comb(2*j,j),4**j)
def triangular_base(N):
    d=4*N-3
    q=isqrt(d)
    if q*q==d:
        assert q%2
        x=(q-1)//2
        assert x*x+x+1==N
        return x

# Any collision involves at least one length >= 4, for which y^3 < N.
cap=10**15
hits=[]
seen={}
y=2
while y**3<cap:
    n,N=4,1+y+y*y+y**3
    while N<=cap:
        if N in seen:
            hits.append((N,seen[N],(y,n)))
        x=triangular_base(N)
        if x is not None:
            hits.append((N,(x,3),(y,n)))
        seen[N]=(y,n)
        n,N=n+1,y*N+1
    y+=1
assert hits==[(31,(5,3),(2,5)),(8191,(90,3),(2,13))]
print("441 cap, long repunits, collisions",cap,len(seen),hits)
# All square bases for m=3, n=2t. Check the entire finite complement.
tested=0
for t in range(2,13):
    D=lcm(*[(2*C(j)).denominator for j in range(t)])
    assert 24*2**(2*t-2)>13*(2*t+1)
    bound=Fraction(8,3)*C(t)*D
    for z in range(2,int(bound)+1):
        y=z*z
        N=(y**(2*t)-1)//(y-1)
        assert triangular_base(N) is None
        tested+=1
    print("441 length, common denominator, floor of cutoff",2*t,D,int(bound))
print("441 square-base finite cases",tested)
