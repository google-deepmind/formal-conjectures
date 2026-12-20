"""Directed bridges, irreducible lengths, and outward rational bounds."""
from math import prod

def counts(d,N):
    c=[0]*(N+1);b=c.copy()
    steps=[(s*(2*N+1)**i,s if i==0 else 0) for i in range(d) for s in (-1,1)]
    def walk(v,n,x,m,half):
        c[n]+=1
        if half and x==m:b[n]+=1
        if n==N:return
        for step,dx in steps:
            y=v+step
            if y not in seen:
                seen.add(y)
                walk(y,n+1,x+dx,max(m,x+dx),half and x+dx>0)
                seen.remove(y)
    seen={0}
    walk(0,0,0,0,True)
    return c,b

def floor_root(test,top):
    l,r=0,top
    assert test(l) and not test(r)
    while l+1<r:
        z=(l+r)//2
        if test(z):l=z
        else:r=z
    return l

D=10**6
for d,N in [(1,18),(2,13),(3,9),(4,7)]:
    c,b=counts(d,N)
    q=2*d
    I=[0]
    for n in range(1,N+1):
        I.append(b[n]-sum(I[k]*b[n-k] for k in range(1,n)))
        assert I[-1]>=0 and b[n]>0
        assert all(c[n]*q<=c[k]*c[n+1-k] for k in range(1,n+1))
    L=floor_root(lambda z:sum(I[k]*D**k*z**(N-k) for k in range(1,N+1))>=z**N,D*q+1)
    U=1+min(floor_root(lambda z:z**(n-1)*q<=c[n]*D**(n-1),D*q+1) for n in range(2,N+1))
    assert L<U
    print(582,d,N,c[-1],b[-1],I[1:],L,U,'scale',D)

# States are translated (k-1)-step paths. Each edge tests a whole k-step window.
from fractions import Fraction
def memory(k,t):
    def states(p):
        if len(p)==k:
            yield p
            return
        for s in (1,-1,2*k+1,-2*k-1):
            if p[-1]+s not in p:
                yield from states(p+(p[-1]+s,))
    ix={p:i for i,p in enumerate(states((0,)))}
    edges=[]
    for p in ix:
        edges.append([ix[tuple(u-p[1] for u in p[1:]+(p[-1]+s,))]
                      for s in (1,-1,2*k+1,-2*k-1) if p[-1]+s not in p])
    v=[1]*len(ix)
    for i in range(t+1):
        w=[sum(v[j] for j in a) for a in edges]
        if i==0: assert sum(w)==sq[k]
        if i==t:
            # One positive test vector even if a state has no extension.
            x=[u+1 for u in v]
            rho=max(Fraction(sum(x[j] for j in a),x[l]) for l,a in enumerate(edges))
            cap=-((-rho.numerator*D)//rho.denominator)
            assert all(D*sum(x[j] for j in a)<=cap*x[l] for l,a in enumerate(edges))
            print(582,'memory',k,len(ix),'upper',cap,'scale',D)
        v=w
sq=counts(2,10)[0]
for k in (4,6,8,10): memory(k,40)
