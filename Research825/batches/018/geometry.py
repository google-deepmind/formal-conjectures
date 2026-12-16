"""Exact small tests for the conic, degree and exceptional-line arguments."""
from itertools import product,combinations
from collections import Counter
from math import comb

def line_max(A,p):
    return max(max(Counter((y-m*x)%p if m<p else x for x,y in A).values()) for m in range(p+1))

def involutions(p):
    pts=range(p+1) # p denotes infinity
    # finite points off y=x^2
    table={}
    for b,c in product(range(p),repeat=2):
        if (b*b-c)%p==0:
            continue
        def partner(t):
            if t==p:
                return b
            if t==b:
                return p
            return (b*t-c)*pow(t-b,-1,p)%p
        perm=[partner(t) for t in pts]
        assert all(perm[perm[t]]==t for t in pts)
        assert sum(t==perm[t] for t in pts)<=2
        for t in range(p):
            u=perm[t]
            if u!=p:
                assert (c-(t+u)*b+t*u)%p==0
        table[b,c]=perm
    arc=[(t,(t*t+1)%p) for t in range(p)]
    assert line_max(arc,p)==2
    powers=Counter((t,table[P][t]) for t in pts for P in arc)
    assert max(powers.values())<=2
    print('092 p, tested involutions, largest transporter intersection',p,len(table),max(powers.values()))

def rank(A,p,d):
    basis={}
    for x,y in A:
        row=[pow(x,i,p)*pow(y,h-i,p)%p for h in range(d+1) for i in range(h+1)]
        for i,b in enumerate(row):
            if b:
                if i not in basis:
                    basis[i]=[z*pow(b,-1,p)%p for z in row]
                    break
                for j in range(i,len(row)):
                    row[j]=(row[j]-b*basis[i][j])%p
    return len(basis)

def degree(k,p):
    ds=[3]*(k//2) if k%2==0 else [3]*((k-3)//2)+[4]
    D=sum(ds)
    A={(x,(x**d+i)%p) for i,d in enumerate(ds) for x in range(1,(p-1)//d+1)}
    cap=line_max(A,p)
    assert cap<=k and rank(A,p,D-1)==comb(D+1,2)
    assert rank(A,p,D)<comb(D+2,2)
    print('093 p, k, size, maximum collinear, least vanishing degree',p,k,len(A),cap,D)

def classes(p):
    return [(1,a,b) for a,b in product(range(p),repeat=2)]+[(0,1,a) for a in range(p)]+[(0,0,1)]

def pencil(p):
    # Smooth conic XZ=Y^2. Add points on Z=0 to make a blocking set.
    points=classes(p)
    C={(x,y,z) for x,y,z in points if (x*z-y*y)%p==0}
    assert len(C)==p+1
    empty=0
    hits=Counter()
    for a,b,c in points:
        if any((a*x+b*y+c*z)%p==0 for x,y,z in C):
            continue
        empty+=1
        for x,y,z in points:
            if (a*x+b*y+c*z)%p==0:
                hits[x,y,z]+=1
    assert empty==p*(p-1)//2
    assert set(hits.values())=={(p-1)//2,(p+1)//2}
    assert len(hits)==p*p
    print('096 p, avoiding lines, min/max through off-curve points',p,empty,min(hits.values()),max(hits.values()))

for p in (5,7,11,17,23,31):
    involutions(p)
    pencil(p)
for k in range(2,10):
    degree(k,251)
