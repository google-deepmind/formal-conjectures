"""Odd aliquot sums. Exact enumeration of the two- and three-prime layers."""
from math import isqrt

M=1_000_001
prime=bytearray([1])*(M+1)
prime[:2]=bytes(2)
for i in range(2,isqrt(M)+1):
    if prime[i]:
        prime[i*i::i]=bytes((M-i*i)//i+1)
P=[i for i in range(M+1) if prime[i]]
def aliquot(n):
    return sum(d+(n//d if n//d!=d else 0)
               for d in range(1,isqrt(n)+1) if n%d==0)-n
assert all(aliquot(n)!=5 for n in range(1,26))
assert list(map(aliquot,(2,4,8)))==[1,3,7]
record=(0,0)
for m in range(9,M+1,2):
    a=next(p for p in P if p<m-1-p and prime[m-1-p])
    record=max(record,(a,-m))
print(649,'distinct semiprime test',M,'max least p',record[0],'first m',-record[1])

cube=set()
sq=set()
triple=set()
for i,p in enumerate(P):
    if p*p>M-1: break
    if 1+p+p*p<=M: cube.add(1+p+p*p)
    for q in P:
        m=1+(p+1)*(p+q)
        if m>M:break
        if p!=q and m%2:sq.add(m)
    if p==2:continue
    for j in range(i+1,len(P)):
        q=P[j]
        if 1+p+q+p*q+(1+p+q)*q>=M:break
        for k in range(j+1,len(P)):
            r=P[k]
            m=1+p+q+p*q+(1+p+q)*r
            if m>M:break
            assert (p+1+q)*(p+1+r)==m+p*(p+1)
            triple.add(m)
S=cube|sq|triple
print(649,'cube, square times prime, squarefree, union',len(cube),len(sq),len(triple),len(S))
D={2*p+1 for p in P if 5<=p<=(M-1)//2}
assert not (D&(cube|sq))
print(649,'prime midpoint',len(D),'three-prime hits',len(D&S),'first misses',sorted(D-S)[:10])
# Independent sieve of the proper-divisor sum and Omega through the cubic bound.
H=1001
N=isqrt((H-1)**3)
s=[0]*(N+1)
omega=[0]*(N+1)
for d in range(1,N+1):
    for k in range(2*d,N+1,d):s[k]+=d
    if prime[d]:
        t=d
        while t<=N:
            for k in range(t,N+1,t):omega[k]+=1
            t*=d
assert {s[n] for n in range(1,N+1) if omega[n]==3 and s[n]%2 and s[n]<=H}=={m for m in S if m<=H}
for n in range(2,N+1):
    if omega[n]>=4: assert n**3<=(s[n]-1)**4
print(649,'independent divisor sieve',N,'matches through',H)
L={3*(p-4) for p in P if p%28==17 and 3*(p-4)<=M}
assert not (L&S)
assert all((x*x+x+1)%7!=4 for x in range(7))
print(649,'progression obstruction count',len(L),'first',sorted(L)[:6])
# All even preimages for odd targets <= M must be squares or twice squares <= 2M.
evens={aliquot(k*i*i) for k in (1,2) for i in range(1,isqrt(2*M//k)+1) if k*i*i%2==0}
assert {s[n] for n in range(2,N+1,2) if s[n]%2 and s[n]<=H}=={m for m in evens if m<=H}
print(649,'progression with even witness',len(evens&L),'remaining',len(L-evens))
