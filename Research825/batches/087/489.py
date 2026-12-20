"""Cartesian lifting of an optimal odd-regular linear forest partition."""
from collections import Counter
from math import gcd

def edge(u,v):
    assert u!=v
    return (min(u,v),max(u,v))

def check(n,parts,graph):
    deg=Counter()
    seen=set()
    pairs={}
    for i,part in enumerate(parts):
        parent=list(range(n))
        def root(x):
            while parent[x]!=x:
                x=parent[x]
            return x
        d=Counter()
        for u,v in part:
            assert (u,v) not in seen and 0<=u<v<n
            seen.add((u,v))
            d.update([u,v])
            a,b=root(u),root(v)
            assert a!=b
            parent[a]=b
        ends={}
        for u in range(n):
            assert d[u] in (1,2)
            if d[u]==1:
                assert u not in pairs
                a=root(u)
                pairs[u]=(i,int(a in ends))
                ends[a]=ends.get(a,0)+1
        assert all(t==2 for t in ends.values())
        deg.update(d)
    assert seen==graph and len(pairs)==n
    assert all(deg[u]==2*len(parts)-1 for u in range(n))
    return pairs

def lift(base,m,D):
    n,parts,graph=base
    pairs=check(n,parts,graph)
    out=[{edge(m*x+h,m*y+h) for x,y in part for h in range(m)} for part in parts]
    target={edge(m*x+h,m*y+h) for h in range(m) for x,y in graph}
    for d in D:
        assert 0<2*d<m and gcd(d,m)==1
        t=d*((m+1)//2)%m
        color=set()
        for x in range(n):
            i,s=pairs[x]
            vert={edge(m*x+h,m*x+(h+d)%m) for h in range(m)}
            cut=edge(m*x+(s-t)%m,m*x+(s+t)%m)
            assert cut in vert
            target.update(vert)
            color.update(vert-{cut})
            out[i].add(cut)
        out.append(color)
    check(n*m,out,target)
    return n*m,out,target

# Petersen graph with a two-forest partition, independently checked by check().
P={edge(i,(i+1)%5) for i in range(5)}|{edge(i,i+5) for i in range(5)}|{edge(5+i,5+(i+2)%5) for i in range(5)}
a={(0,1),(1,2),(2,3),(3,4),(4,9),(6,9),(6,8),(5,8),(5,7)}
base=10,[a,P-a],P
check(*base)
cases=total=0
for m in range(3,20,2):
    units=[d for d in range(1,(m+1)//2) if gcd(d,m)==1]
    for mask in range(1,2**len(units)):
        D=[d for j,d in enumerate(units) if mask>>j&1]
        n,parts,graph=lift(base,m,D)
        cases+=1
        total+=len(graph)
print("489 products, edges",cases,total)
g=base
for m,D in [(9,[1,2,4]),(11,[1,3,4]),(5,[1,2])]:
    g=lift(g,m,D)
print("489 iterated vertices, degree, edges, colors",g[0],2*len(g[1])-1,len(g[2]),len(g[1]))
