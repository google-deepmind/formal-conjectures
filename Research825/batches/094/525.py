"""Exact specialization gaps for a five-term family. No log or float evaluation."""
from fractions import Fraction as F
from math import comb

def walks(k,x,y):
    # (x+y,x-y) has independent sign increments.
    def count(t):
        return comb(k,(k+t)//2) if abs(t)<=k and (k+t)%2==0 else 0
    return count(x+y)*count(x-y)

K=160
for n in range(2,33):
    # Independent one-dimensional recurrence for early moments.
    dist={0:1}
    gap=F(0)
    for k in range(1,K+1):
        extra=2*sum(walks(k,n*j,-j) for j in range(1,k//(n+1)+1))
        if k<=n+2:
            nxt={}
            for t,v in dist.items():
                for h in (-n,-1,1,n):
                    nxt[t+h]=nxt.get(t+h,0)+v
            dist=nxt
            assert dist.get(0,0)==walks(k,0,0)+extra
        if k<=n:assert extra==0
        if k==n+1:assert extra==2*k
        gap+=F(extra,k*5**k)
    tail=5*F(4,5)**(K+1)/(K+1)
    assert gap>=F(2,5**(n+1))
    assert gap+tail<=5*F(4,5)**(n+1)/(n+1)
    if n in (2,4,8,16,24,32):
        print('525',n,'gap bracket in 1e-18 units',gap*10**18//1,-(-(gap+tail)*10**18//1))
