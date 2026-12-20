"""ID 440. Exact Gaussian-integer tail maps for nested pairs of poles."""
from math import factorial as fac
from itertools import product
from random import Random

ZERO, ONE, I = (0,0), (1,0), (0,1)
def add(a,b):
    return a[0]+b[0], a[1]+b[1]
def neg(a):
    return -a[0], -a[1]
def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def norm2(a):
    return a[0]*a[0]+a[1]*a[1]
def weight(p,n,k):
    q,r=divmod(2*k*fac(n+p),fac(p-k)*fac(p+k)*fac(n-p-1)*(n*n-k*k))
    assert r==0
    return q
def test(poles,N):
    p=len(poles)//2
    c=[ONE]+[ZERO]*N
    A=[[ZERO]*(p+1) for _ in range(N+1)]
    for j in range(1,p+1):
        for pole in poles[2*j-2:2*j]:
            for m in range(1,N-j+1):
                c[m]=add(c[m],mul(pole,c[m-1]))
        for r in range(j,N+1):
            A[r][j]=c[r-j]
    exact=all(a==ONE for a in poles)
    for n in range(p+1,N+1):
        row=A[n].copy()
        for k in range(p,0,-1):
            w=weight(p,n,k)
            assert norm2(row[k]) <= w*w
            if exact:
                assert row[k] == ((-1)**(p-k)*w,0)
            for j in range(1,k):
                row[j]=add(row[j],neg(mul(row[k],A[k][j])))
    return (N-p)*p

U=[ZERO,ONE,neg(ONE),I,neg(I)]
for p in range(1,5):
    count=sum(test((a,b)*p,p+10) for a,b in product(U,repeat=2))
    print("440 repeated pairs p and checks",p,count)
for p in (1,2,3):
    count=sum(test(v,p+5) for v in product(U,repeat=2*p))
    print("440 all nested lists p and checks",p,count)
R=Random(440)
for p in (4,8,12,16,24):
    count=test([ONE]*(2*p),p+20)
    for _ in range(32):
        count+=test(R.choices(U,k=2*p),p+20)
    print("440 Koebe and seeded lists p and checks",p,count)
assert abs(3-4*2)==weight(2,3,1)==5 < 3+4*2
