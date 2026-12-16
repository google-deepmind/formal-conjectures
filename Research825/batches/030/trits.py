"""ID 197. Ternary Golay phase obstruction, exact arithmetic throughout."""
from math import comb,prod
from fractions import Fraction as F
def q(h):
    return F(prod(h-j for j in (0,2,3,5,6)),11*9*8*6*5)
assert q(11)==1 and min(q(h) for h in range(12))==0
assert sum(comb(11,h)*2**(11-h)*q(h) for h in range(12))/3**11==F(1,729)
from itertools import product,combinations_with_replacement
from collections import Counter
T=list(product(range(3),repeat=6))
g=(2,2,1,2,0,1)
def code(a):
    return tuple(sum(g[k-i]*a[i] for i in range(6) if 0<=k-i<6)%3 for k in range(11))
C={a:code(a) for a in T}
weights=Counter(11-x.count(0) for x in C.values())
assert weights=={0:1,5:132,6:132,8:330,9:110,11:24}
print('197 weight enumerator',sorted(weights.items()))
P=[]
for a,x in C.items():
    if x.count(0)==6 and a<tuple(-j%3 for j in a):
        B=[b for b,y in C.items() if any(y) and not any(i*j for i,j in zip(x,y))]
        assert len(B)==2
        b=B[0]
        P.append((a,b))
R=[tuple((a[i]*b[j]+a[j]*b[i])%3 for i,j in combinations_with_replacement(range(6),2)) for a,b in P]
def rank(rows):
    piv={}
    for v in rows:
        a=list(v)
        for i in range(len(v)):
            if not a[i]:continue
            if i not in piv:
                piv[i]=[x*a[i]%3 for x in a]
                break
            a=[(x-y*a[i])%3 for x,y in zip(a,piv[i])]
    return piv
assert len(P)==66 and len(rank(R))==10
def terms(d):
    return [t for t in T if sum(t)==d]
def dec(a,i):
    return a[:i]+(a[i]-1,)+a[i+1:]
def tr(a,b):
    v=Counter()
    for i,j,k in product(range(6),repeat=3):
        q=tuple((i,j,k).count(l) for l in range(6))
        v[q]+=a[i]*a[j]*b[k]
    return v
D=terms(3)
W=rank([tuple(V[t]%3 for t in D) for a,b in P for V in (tr(a,b),tr(b,a))])
assert len(W)==44 and len(D)==50
for d in range(4,13):
    U=terms(d)
    m={t:i for i,t in enumerate(D)}
    W=rank([tuple(v[m[dec(t,i)]] if t[i] else 0 for t in U) for v in W.values() for i in range(6)])
    assert len(W)==len(U)-(d==4)
    print('197 degree, rank, size',d,len(W),len(U))
    D=U
def null(W,n):
    x=[0]*n
    x[next(i for i in range(n) if i not in W)]=1
    for i in sorted(W,reverse=True): x[i]=-sum(a*b for a,b in zip(W[i],x))%3
    return x
D=terms(3)
W=rank([tuple(V[t]%3 for t in D) for a,b in P for V in (tr(a,b),tr(b,a))])
U=terms(4)
m={t:i for i,t in enumerate(D)}
W=rank([tuple(v[m[dec(t,i)]] if t[i] else 0 for t in U) for v in W.values() for i in range(6)])
z=dict(zip(U,null(W,len(U))))
def mtx(a,b):
    return [[sum(a[u]*b[v]*z.get(tuple((i,j,u,v).count(l) for l in range(6)),0) for u,v in product(range(6),repeat=2))%3 for j in range(6)] for i in range(6)]
assert all(not rank(mtx(a,b)) for a,b in P)
def quartic(a):
    s=0
    for t,b in z.items():
        q=b
        for f,e in zip(a,t):
            q*=f**e*(2 if e==2 else 1)
        s+=q
    return s%3
S=[r+((quartic(tuple(x+y for x,y in zip(a,b)))-quartic(a)-quartic(b))%3,) for r,(a,b) in zip(R,P)]
ix=sorted(rank(S))
assert len(ix)==10
passed=sum(all(sum(a*r[i] for a,i in zip(x,ix))%3 for r in S)
           for x in product(range(3),repeat=len(ix)))
print('197 dimension, vectors checked, nowhere-zero',len(ix),3**len(ix),passed)
assert not passed
