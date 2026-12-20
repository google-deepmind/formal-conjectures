"""Generate all opposite pairs by primitive Pythagorean triples and scaling."""
from math import gcd,isqrt
from collections import defaultdict
N=100000
D=defaultdict(set)
for m in range(2,isqrt(N)+1):
 for n in range(1,m):
    h=m*m+n*n
    if h>N:break
    if (m-n)%2 and gcd(m,n)==1:
        a,b=m*m-n*n,2*m*n
        for c in range(h,N+1,h):
            u=2*a*b*(c//h)**2
            assert 0<u<c*c and all(isqrt(k)**2==k for k in (c*c-u,c*c+u))
            D[c].add(u)
for c in range(1,501):
 assert D[c]=={c*c-x*x for x in range(1,c) if isqrt(2*c*c-x*x)**2==2*c*c-x*x}
counts=[0]*4
for c,S in D.items():
 if len(S)<4:continue
 counts[0]+=1
 for a in S:
    for b in S:
        if a<=b or a==2*b:continue
        counts[1]+=1
        counts[2]+=a-b in S
        counts[3]+=a+b in S
        assert not (a-b in S and a+b in S)
print('500 centers with >=4 offsets, eligible pairs, difference hits, sum hits',counts)
