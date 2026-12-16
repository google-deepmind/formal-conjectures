"""334. Enumerate with bounded total multiplicity, no height cutoff."""
from math import isqrt
from functools import lru_cache

@lru_cache(maxsize=300000)
def prime(p):
    return p>=2 and (p==2 or p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2)))

def check(a,u,b,v):
    if u==v==a+b+1 and a!=b:
        hits.add(tuple(sorted((a,b))))

def run(a,u,b,v,left,right,lo):
    global nodes,largest
    nodes+=1
    if not left or not right:
        if not right:
            a,u,b,v,left,right=b,v,a,u,right,left
        # Finished a. Factor its unique possible partner with remaining budget.
        n=u-a-1
        if n<=0 or n%b:
            return
        c=n//b
        while c>1 and right:
            p=next((d for d in range(2,isqrt(c)+1) if c%d==0),c)
            if p<lo or b%p==0:
                return
            t=1
            while c%p==0:
                c//=p
                t*=p
                right-=1
            v*=(t*p-1)//(p-1)
        if c==1 and right==0:
            check(a,u,n,v)
        return
    D=a*v+b*u-u*v
    if D<=0:
        return
    if left==right==1:
        # U=u(p+1)=v(q+1). D*U=uv(a+b-1)
        t,r=divmod(u*v*(a+b-1),D)
        if r or t%u or t%v:
            return
        p,q=t//u-1,t//v-1
        if min(p,q)>=lo and a%p and b%q and prime(p) and prime(q):
            check(a*p,t,b*q,t)
        return
    bound=((left+right+1)*u*v)//D
    largest=max(largest,bound)
    for p in range(lo,bound+1):
        if not prime(p):
            continue
        for A,U,B,V,L,R in ((a,u,b,v,left,right),(b,v,a,u,right,left)):
            if A%p:
                t=1
                for e in range(1,L+1):
                    t*=p
                    run(A*t,U*((p*t-1)//(p-1)),B,V,L-e,R,p)
for k in range(2,10):
    hits=set()
    nodes=largest=0
    for i in range(1,k//2+1):
        run(1,1,1,1,i,k-i,2)
    print(k,nodes,largest,sorted(hits),flush=True)
    assert hits=={7:{(140,195)},8:{(48,75)},9:{(1050,1925)}}.get(k,set())
