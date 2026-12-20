"""Exact expectation over all labelled tournaments on four vertices."""
from itertools import permutations, product, combinations
from fractions import Fraction as F
n=4
pairs=list(combinations(range(n),2))
def maps(D,k):
    for x in product(range(k),repeat=max(max(a) for a in D)+1):
        yield [(x[u],x[v]) for u,v in D]
def count(D,k,W,inj=False):
    return sum(prod(W[u][v] for u,v in y) for y in maps(D,k)
               if not inj or len({i for e in y for i in e})==len(D)+1)
from math import prod,perm
for r in (0,1,2,3,4):
    W=[[F(1,2),F(r,4)],[1-F(r,4),F(1,2)]]
    law=[]
    for bits in product(range(2),repeat=6):
        G=[[0]*n for _ in range(n)]
        for (u,v),b in zip(pairs,bits):G[u][v]=b;G[v][u]=1-b
        pr=sum(prod(W[x[u]][x[v]] if b else W[x[v]][x[u]] for (u,v),b in zip(pairs,bits))
               for x in product(range(2),repeat=n))/2**n
        law.append((pr,G))
    assert sum(p for p,G in law)==1
    for D in ([(0,1),(1,2)],[(1,0),(1,2)],[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)]):
        h=len(D)+1
        t=count(D,2,W)/2**h
        assert sum(p*count(D,n,G,True) for p,G in law)==perm(n,h)*t
        for _,G in law:
            V=[[F(1,2) if i==j else G[i][j] for j in range(n)] for i in range(n)]
            assert count(D,n,G)<=count(D,n,V)
    print(594,r,'/4',len(law),'hosts')
