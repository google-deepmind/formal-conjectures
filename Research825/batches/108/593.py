"""Enumerate labelled trees by Prüfer words. Pair incidences, orient and test."""
from itertools import product,combinations

def tree(n,w):
    left=set(range(n))
    e=[]
    for j,u in enumerate(w):
        v=min(left-set(w[j:]))
        left.remove(v)
        e.append((v,u))
    return e+[tuple(sorted(left))]

def orient(n,e):
    adj=[[] for _ in range(n)]
    for u,v in e:adj[u].append(v);adj[v].append(u)
    nxt={};starts=[]
    for u,L in enumerate(adj):
        for v,w in zip(L[::2],L[1::2]):
            nxt[u,v]=w;nxt[u,w]=v
        if len(L)%2: starts.append((u,L[-1]))
    paths=[]
    while starts:
        u,v=starts.pop()
        p=[u,v]
        while (v,u) in nxt:
            u,v=v,nxt[v,u]
            p.append(v)
        starts.remove((v,u));paths.append(p)
    odd=[j for j,L in enumerate(adj) if len(L)>1 and len(L)%2]
    even=sum(len(L)>0 and len(L)%2==0 for L in adj)
    if len(odd)>1:
        for p in paths:
            if p[-1]==odd[0] or p[0]==odd[1]:p.reverse()
    D=[(u,v) for p in paths for u,v in zip(p,p[1:])]
    assert sorted(map(sorted,D))==sorted(map(sorted,e))
    b=[sum((u==i)-(v==i) for u,v in D) for i in range(n)]
    assert max(map(abs,b))<=1
    assert even or len(odd)<2 or (b[odd[0]],b[odd[1]])==(1,-1)
    return D

def run():
    for n in range(2,7):
        total=0
        for w in product(range(n),repeat=n-2):
            e=tree(n,w);D=orient(n,e)
            # Exact normalized density, 2W = 1 + skew/2^m, three equal blocks.
            q=2**(n-1)
            rows=[[1]*3 for _ in range(n)]
            for u,v in e:
                s=1 if (u,v) in D else -1
                for j in range(3):
                    rows[v][j]*=sum(rows[u][i]*(q+s*((i>j)-(i<j))) for i in range(3))
            den=3**n*q**(n-1)
            assert sum(rows[e[-1][1]])<=den
            total+=1
        assert total==n**(n-2)
        print(593,n,total)
if __name__=='__main__':run()
