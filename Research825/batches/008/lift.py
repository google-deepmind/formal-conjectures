"""Exact Sidon tests, including non-split extensions. Python standard library."""
from itertools import product, combinations_with_replacement
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'007'))
from sidon import difference_set


def field(p,n):
    # First monic degree n modulus without a monic divisor up to degree n/2.
    def divides(f,g):
        t=list(f)
        for i in range(len(f)-len(g),-1,-1):
            c=t[i+len(g)-1]
            for j,b in enumerate(g):
                t[i+j]=(t[i+j]-c*b)%p
        return not any(t)
    divisors=[g+(1,) for d in range(1,n//2+1) for g in product(range(p),repeat=d)]
    xs=list(product(range(p),repeat=n))
    f=next(a+(1,) for a in xs if a[0] and not any(divides(a+(1,),g) for g in divisors))
    def mul(x,y):
        t=[0]*(2*n-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                t[i+j]+=a*b
        for i in reversed(range(n,len(t))):
            c=t[i]
            for j,a in enumerate(f):
                t[i-n+j]-=c*a
        return tuple(v%p for v in t[:n])
    return xs,mul,f


def verify(A,mods):
    assert len(set(A))==len(A)
    seen={}
    doubles=0
    for i,j in combinations_with_replacement(range(len(A)),2):
        s=tuple((a+b)%m for a,b,m in zip(A[i],A[j],mods,strict=True))
        if s in seen:
            assert i==j and seen[s][0]==seen[s][1]
            doubles+=1
        seen[s]=(i,j)
    print("order factors",mods,"size",len(A),"distinct sums",len(seen),"allowed repeated doubles",doubles)


def odd(p,r):
    # Kernel and quotient both have dimension 4r. The quotient uses a parabola.
    U,mul,f=field(p,2*r)
    T=[u+mul(u,u) for u in U]
    V,prod,g=field(p,3*r)
    print("odd moduli",p,f,g)
    A=[]
    for z in V:
        i=sum(c*p**j for j,c in enumerate(z[r:]))
        h=z[:r]+prod(z,z)
        A.append(tuple(a+p*b for a,b in zip(T[i],h,strict=True)))
    verify(A,(p*p,)*(4*r))


def mixed():
    T,_,_=difference_set(7)
    V,mul,g=field(2,6)
    print("mixed modulus",g)
    A=[]
    for z in V:
        i=sum(c*2**j for j,c in enumerate(z[3:]))
        A.append((T[i],)+z[:3]+mul(z,mul(z,z)))
    verify(A,(57,)+(2,)*9)


if __name__=="__main__":
    assert __debug__
    for p,r in [(3,1),(5,1),(7,1),(3,2)]:
        odd(p,r)
    mixed()
    # Two distinct fibre differences in the kernel, equal after translating sums.
    verify([(0,0,0),(0,0,1),(1,0,0),(1,1,1)],(2,2,2))
    def add(x,y):
        return ((x[0]+y[0])%4,(x[1]+y[1])%2)
    assert add((0,0),(0,1))==add((1,0),(3,1))
