"""Exact ingredient tests for 094 and 095. No numerical optimization."""
from itertools import product, combinations

from fractions import Fraction as F

def check(p, lam, budgets):
    D = next(d for d in range(2,p) if all(i*i%p!=d for i in range(p)))
    V=list(product(range(p),repeat=2))
    def q(v):
        return (v[0]*v[0]-D*v[1]*v[1])%p
    def add(a,b):
        return ((a[0]+b[0])%p,(a[1]+b[1])%p)
    def mul(t,v):
        return t*v[0]%p,t*v[1]%p
    def div(x,y):
        return x*pow(y,-1,p)%p
    levels=[[] for _ in range(p)]
    for v in V:
        levels[q(v)].append(v)
    assert levels[0]==[(0,0)] and all(len(r)==p+1 for r in levels[1:])
    # Two incomplete slices. Force at least one uncovered noncritical point.
    X,Y=set(),set()
    for i,v in enumerate(levels[1]):
        if i>=min((p+1)//2,int(budgets[1]*p*p)):
            X.add(mul(2,v))
        else:
            Y.add(v)
    for H,b in zip((X,Y),budgets):
        m=int(b*p*p)
        assert len(H)<=m
        for v in V:
            if len(H)==m: break
            if q(v)==(4 if H is X else 1): continue
            H.add(v)
    C={(c,r):{add(c,v) for v in levels[r]} for c in V for r in range(1,p)}
    if p<=7:
        assert all(len(a&b)<=2 for a,b in combinations(C.values(),2))
    counts=[]
    for H in (X,Y):
        m=len(H)
        counts.append({k:len(H & circle) for k,circle in C.items()})
        hist=sorted(counts[-1].values(),reverse=True)
        assert sum(hist)==m*(p*p-1)
        assert sum((h*p*p-m*(p+1))**2 for h in hist)==(p*p-p-1)*m*(p*p-m)*p*p
        # Every initial segment gives a test of the two-circle Cauchy bound.
        S=0
        for j,h in enumerate(hist,1):
            S+=h
            assert S*S<=m*j*(p-1+2*j)
    inv=div(1,lam)
    pairs={}
    nonzero=critical=plain=singular=0
    for t in range(2,p):
        a=(1-t+t*inv)%p
        if not a:
            singular+=1
            continue
        direct={}
        for x,y in product(V,repeat=2):
            u=add(mul(1-t,x),mul(t,y))
            z=((1-t)*q(x)+t*lam*q(y))%p
            old=direct.get((u,z),(0,0))
            direct[(u,z)]=(old[0]+1,old[1]+int(x not in X and y not in Y))
        for c,h in product(V,range(p)):
            u=mul(a,c)
            R=div(h-a*q(c),t*(1-t)*lam*a)
            rows=direct[(u,h)]
            assert rows[0]==len(levels[R])
            if not R:
                assert bool(rows[1])==(c not in X and mul(inv,c) not in Y)
                critical+=int(not rows[1])
                continue
            r=t*t*R%p
            s=(1-t)**2*R%p
            key=c,r,s
            pairs[key]=pairs.get(key,0)+1
            if not rows[1]:
                nonzero+=1
                hits=counts[0][c,r],counts[1][mul(inv,c),s]
                assert sum(hits)>=p+1
                plain+=int(min(hits)>0 and max(hits)<p+1)
    assert singular==int(lam!=1) and max(pairs.values())<=2
    assert plain>=1
    print('094/095 p, scalar, holes, critical gaps, ordinary gaps, ordinary with both sides essential, singular layers',
          p,lam,len(X),len(Y),critical,nonzero,plain,singular)

if __name__=='__main__':
    for p in (5,7,11,13,17):
        for lam in (1,3):
            check(p,lam,(F(13,50),F(13,50)))
    for p in (11,13,17):
        check(p,1,(F(8,25),F(1,100)))
    u,v=F(13,50),F(13,50)
    assert 2*u<(1-v)**2 and 2*v<(1-u)**2 and 8*u>1
    u,v=F(8,25),F(1,100)
    assert F(81,100)**2>2*u and F(15,100)**2>2*v
