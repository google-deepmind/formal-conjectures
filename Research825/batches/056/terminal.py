"""334. One unrestricted prime power left on each side."""
from math import isqrt

def prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))

def exponent(z,p):
    k=0
    while z>1 and z%p==1:
        z//=p
        k+=1
    return k if z==1 else 0

def check(A,B):
    u,v=sigma[A],sigma[B]
    D=A*v+B*u-u*v
    if D<=0:
        return
    for p in range(2,1+(A*v+B*u)//D):
        if A%p==0 or not prime(p):
            continue
        d=D*p-A*v
        if d==0:
            continue
        if d<0:
            # T >= v*q and p<=q.
            cap=u*(p+A+B)//(-d)
        else:
            cap=B*u*p//d
        for q in range(p,cap+1):
            den=B*u*p-d*q
            if den<=0 or B%q==0:
                continue
            T,r=divmod(u*v*(p*q+A*q+B*p),den)
            if r or T%u or T%v:
                continue
            e=exponent(T//u,p)
            f=exponent(T//v,q)
            if not e or not f or not prime(q):
                continue
            m,n=A*p**e,B*q**f
            assert m+n+1==T
            if m!=n:
                hits.add(tuple(sorted((m,n))))

sigma={a:sum(d for d in range(1,a+1) if a%d==0) for a in range(1,101)}
hits=set()
for a in sigma:
    for b in sigma:
        check(a,b)
assert {(48,75),(140,195)}<=hits
print("334 terminal",len(hits),sorted(hits))
