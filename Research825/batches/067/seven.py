"""ID 387. Exact signed search above the pair {-1,1}."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import combinations
B=50000
V=[]
for m in range(2,isqrt(B)+1):
    for n in range(1,min(m-1,isqrt(B-m*m))+1):
        if (m-n)%2 and gcd(m,n)==1:
            u,v,w=m*m-n*n,2*m*n,m*m+n*n
            a,d=2*u*v,w*w
            assert gcd(a,d)==1 and 0<a<d and d+a==(u+v)**2 and d-a==(u-v)**2
            V.extend([(a,d),(-a,d)])
assert len(set(V))==len(V)
N=len(V)
adj=[(1<<i)-1 for i in range(N)]
for p in (13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
    sq={x*x%p for x in range(p)}
    cls={}
    for i,(a,d) in enumerate(V):
        key=(a*pow(d,-1,p)%p,1) if d%p else (1 if a%p in sq else -1,0)
        if not key[1] and key[0]==-1:
            key=(next(r for r in range(p) if r not in sq),0)
        cls[key]=cls.get(key,0)|(1<<i)
    masks={key:sum(mask for (b,e),mask in cls.items() if (key[0]*b+key[1]*e)%p in sq)
           for key in cls}
    for key,mask in cls.items():
        while mask:
            t=mask&-mask
            adj[t.bit_length()-1]&=masks[key]
            mask-=t
def indices(mask):
    while mask:
        t=mask&-mask
        yield t.bit_length()-1
        mask-=t

def edge(i,j):
    a,d=V[i]
    b,e=V[j]
    h=a*b+d*e
    return isqrt(h)**2==h
remain=sum(m.bit_count() for m in adj)
for i in range(N):
    adj[i]=sum(1<<j for j in indices(adj[i]) if edge(i,j))
for i in range(min(400,N)):
    assert all(edge(i,j)==bool(adj[i]>>j&1) for j in range(i))
    assert edge(i,i^1)
def label(i):
    a,d=V[i]
    return isqrt(d+a)*isqrt(d-a)
def sq(n):
    return isqrt(n)**2==n
assert not any(sq(label(i)) for i in range(N))
assert all(sq(label(i)*label(j))==(j==i^1) for i in range(N) for j in indices(adj[i]))
sizes=[0]*6
tri=[]
example=[]
def grow(path,mask):
    global example
    sizes[len(path)]+=1
    if len(path)==3:
        i,j,h=path
        x,y,z=[F(*V[b]) for b in path]
        tri.append((sq(label(i)*label(j)*label(h)),x+y+z+x*y*z==0))
    if len(path)>len(example):
        example=path
    if len(path)<5:
        for i in indices(mask):
            grow(path+[i],mask&adj[i])
grow([], (1<<N)-1)
print('387 hypotenuse bound, raw pairs, survivors, clique counts 1..5',
      B,N*(N-1)//2,remain,sizes[1:])
T=[F(-1),F(1)]+[F(*V[i]) for i in example]
def square(z):
    return z>=0 and all(isqrt(k)**2==k for k in (z.numerator,z.denominator))
assert all(square(1+x*y) for x,y in combinations(T,2))
print('example',*(str(z) for z in T))
from collections import Counter
print('387 triangle squareclass product trivial, regular',Counter(tri))
