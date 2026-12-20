"""ID 482. Exact rank and auxiliary-polynomial certificates. Standard Python 3."""
from itertools import product
from math import gcd

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def divide(a,b,p=0):
    a=trim(a[:])
    while len(a)>=len(b):
        t=a[-1]*pow(b[-1],-1,p)%p if p else a[-1]
        assert p or b[-1]==1
        for j,c in enumerate(reversed(b),1):
            a[-j]-=t*c
            if p: a[-j]%=p
        trim(a)
    return a

def rank(f,g,p):
    a=[x%p for x in f]
    b=[x%p for x in g]
    while b:
        a,b=b,divide(a,b,p)
    return len(a)-1

def quotient(a,b):
    a=a[:]
    q=[0]*(len(a)-len(b)+1)
    for i in reversed(range(len(q))):
        q[i]=a[i+len(b)-1]
        for j,c in enumerate(b):
            a[i+j]-=q[i]*c
    assert not any(a)
    return q

# phi(m) >= sqrt(m/2) limits the cyclotomic factors.
C={}
for m in range(1,2*10**2+1):
    g=[-1]+[0]*(m-1)+[1]
    for j in range(1,m):
        if m%j==0:g=quotient(g,C[j])
    C[m]=g
cyclo=[c for c in C.values() if len(c)<=11]

for d in range(2,11,2):
    rows=[]
    for n in range(1,2*d+1):
        for a,b in product(range(5),repeat=2):
            s=a+b
            if gcd(a,b)!=1: continue
            lhs=s**(s*d)*6**(2*n*s)
            rhs=(4**s*a**a*b**b)**d*7**(2*n*s)
            rows.append((n,a,b,lhs,rhs))
    cnt=[0]*5
    example=None
    for ds in product(range(-1,2),repeat=d//2):
        f=[1,*ds,*reversed(ds[:-1]),1]
        if any(not divide(f,c) for c in cyclo):continue
        cnt[0]+=1
        B={}
        for n in range(1,2*d+1):
            for sign in (-1,1):
                g=[sign]+[0]*(n-1)+[1]
                ps=[p**rank(f,g,p) for p in (2,3,5,7)]
                B[n,sign]=(ps[0],ps[0]*ps[1]*ps[2]*ps[3])
        passed=[False]*4
        for n,a,b,L,R in rows:
            for j in (0,1):
                if (B[n,-1][j]**a*B[n,1][j]**b)**2*L>R:
                    passed[2*j+1]=True
                    if a+b==1:passed[2*j]=True
        for j,ok in enumerate(passed):cnt[j+1]+=ok
        if passed[3] and not passed[2] and not example:example=ds
    print("482",d,"eligible, single2, pair2, singlePool, pairPool",cnt,"example",example)
