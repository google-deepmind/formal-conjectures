"""Exhaustive labeled graphs, and all oriented extension pairs through order four."""
from itertools import combinations, product

def graphs(n):
    edges=list(combinations(range(n),2))
    for code in product(range(3), repeat=len(edges)):
        g=[0]*n
        for t,(i,j) in zip(code,edges):
            if t==1:g[i]|=1<<j
            if t==2:g[j]|=1<<i
        yield g

def vertices(mask):
    while mask:
        yield (mask&-mask).bit_length()-1
        mask&=mask-1

def closure(g):
    c=[0]
    for i,row in enumerate(g):
        c += [(s|row|(1<<i)) for s in c]
    return c

def submasks(mask):
    a=mask
    while True:
        yield a
        if not a:break
        a=(a-1)&mask

def oriented(h):
    return all(not(h[v]>>u&1) for u,row in enumerate(h)
               for v in vertices(row & ~(1<<u)))

def inward(h,i):
    return sum(1<<j for j,t in enumerate(h) if t>>i&1)

for n in range(1,6):
    total=pairs=sat=fail=0
    full=(1<<n)-1
    for g in graphs(n):
        total+=1
        c=closure(g)
        b=[(v^i).bit_count() for i,v in enumerate(c)]
        assert any(b[a]<=b[c[a]] for a in (1<<j for j in range(n)))
        if n>4:continue
        G=[v|(1<<i) for i,v in enumerate(g)]
        for extra in product(*(tuple(submasks(full&~(v|inward(G,i)))) for i,v in enumerate(G))):
            H=[x|y for x,y in zip(G,extra)]
            if not oriented(H):continue
            pairs+=1
            R=H.copy()
            for u,row in enumerate(G):
                for v in vertices(row):R[v]&=H[u]
            assert oriented([c[x] for x in R])
            assert all((c[r]&v)==v for r,v in zip(R,G))
            saturated=all(b[h|s]>=b[h] for i,h in enumerate(H)
                          for s in submasks(full&~(h|inward(H,i))))
            delta=sum(b[r]-b[h] for r,h in zip(R,H))
            if saturated:
                sat+=1
                assert delta<=0
            elif delta>0:
                if not fail:print(591,n,'unsaturated example',g,H,delta)
                fail+=1
    assert total==3**(n*(n-1)//2)
    if n<=4:assert pairs==5**(n*(n-1)//2)
    print(591,n,total,pairs,sat,fail)
