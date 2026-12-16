"""ID 403. Exact division-polynomial and group-law cross-checks on 37a1."""
from fractions import Fraction as F
from math import gcd, isqrt

for p,N in [(2,5),(3,7)]:
    assert 1+sum((y*y+y-x**3+x)%p==0 for x in range(p) for y in range(p))==N

def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    if x==u and y+v==-1: return None
    s=(3*x*x-1)/(2*y+1) if P==Q else (v-y)/(u-x)
    w=s*s-x-u
    return w,-1-y-s*(w-x)

def sequence(b,c,d,N):
    a=[0,1,b,c,d]
    for n in range(5,N+1):
        m=n//2
        if n%2:
            v=a[m+2]*a[m]**3-a[m-1]*a[m+1]**3
        else:
            v,rem=divmod(a[m]*(a[m+2]*a[m-1]**2-a[m-2]*a[m+1]**2),b)
            assert rem==0
        assert v and gcd(v,a[-1])==1
        a.append(v)
    return a

N=100
V=sequence(1,-1,1,6*N+1)
assert V[3]==V[6]==-1
assert [V[n] for n in [8,9,12,18]]==[-5,7,29,-7*527]
for m in (1,3,6):
    P=None
    for _ in range(m): P=add(P,(F(0),F(0)))
    x,y=P
    # b2=0, b4=-2, b6=1, b8=-1 in the general Weierstrass formulas.
    b=2*y+1
    c=3*x**4-6*x*x+3*x-1
    d=b*(2*x**6-10*x**4+10*x**3-10*x*x+2*x+1)
    assert all(t.denominator==1 for t in (b,c,d))
    W=sequence(int(b),int(c),int(d),N+1)
    Q=None
    for i in range(1,N+1):
        assert W[i]==V[m*i]*V[m]**(i*i)
        if i<=12:
            Q=add(Q,P)
            assert Q[0]==x-F(W[i-1]*W[i+1],W[i]**2)
    if m==1: continue
    hits=[]
    for i in range(1,N+1):
        val=abs(W[i])
        if val<2: continue
        if val<=10**6:
            if all(val%p for p in range(2,isqrt(val)+1)): hits.append(i)
        else:
            # Proper nonunit divisor certificate, with no probable-prime test.
            assert any(1<abs(V[j])<val and val%V[j]==0
                       for j in range(2,m*i) if (m*i)%j==0)
    print('multiplier, point, prime indices through',N,m,tuple(map(int,P)),hits)
    assert hits==({3:[3,4],6:[2]}[m])

product=1
odd=0
for j in range(1,151):
    t=abs(V[j])
    if j%2 and j>=5:
        while (g:=gcd(t,product))>1: t//=g
        assert t>1
        odd+=1
    product*=abs(V[j])
print('odd primitive checks',odd,'largest V index computed',len(V)-1)
