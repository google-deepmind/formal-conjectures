"""ID 335. Exhaust all labelled trees of sizes 2..7 via Pruefer codes."""
from itertools import product, combinations

def tree(code,n):
    V=set(range(n))
    A=[set() for _ in V]
    for i,v in enumerate(code):
        x=min(V-set(code[i:]))
        A[x].add(v)
        A[v].add(x)
        V.remove(x)
    a,b=V
    A[a].add(b)
    A[b].add(a)
    return A

def check(A):
    leaves=[i for i,t in enumerate(A) if len(t)==1]
    paths={}
    for i in leaves:
        seen={i:frozenset([i])}
        queue=[i]
        for j in queue:
            for t in A[j]:
                if t not in seen:
                    seen[t]=seen[j]|{t}
                    queue.append(t)
        assert len(seen)==len(A)
        paths[i]=seen
    branches={i for i,t in enumerate(A) if len(t)>=3}
    medians=set()
    count=0
    for i,j,k in combinations(leaves,3):
        m,=paths[i][j]&paths[j][k]&paths[k][i]
        medians.add(m)
        count+=1
    assert branches==medians
    return count,len(branches)

for n in range(2,8):
    N=T=B=0
    for c in product(range(n),repeat=n-2):
        t,b=check(tree(c,n))
        N+=1
        T+=t
        B+=b
    assert N==n**(n-2)
    print("335 vertices trees leaf-triples branch-points",n,N,T,B)
