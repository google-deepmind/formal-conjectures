"""Simultaneous conjugacy by deterministic propagation, compared to exhaustive maps."""
from itertools import permutations, product
from math import factorial

def transport(A,B):
    n=len(A[0])
    def extend(x,y):
        f={x:y}
        pending=[x]
        while pending:
            u=pending.pop()
            for a,b in zip(A,B):
                v,w=a[u],b[f[u]]
                if v not in f:
                    if w in f.values():return None
                    f[v]=w
                    pending.append(v)
                elif f[v]!=w:return None
        return f
    U=set(range(n))
    V=U.copy()
    F={}
    while U:
        x=min(U)
        for y in sorted(V):
            f=extend(x,y)
            if f is not None:
                assert set(f)<=U and set(f.values())<=V
                F.update(f)
                U.difference_update(f)
                V.difference_update(f.values())
                break
        else:return None
    return tuple(F[i] for i in range(n))

def valid(A,B,f):
    return sorted(f)==list(range(len(f))) and all(f[a[i]]==b[f[i]] for a,b in zip(A,B)
                                                 for i in range(len(f)))
for n in [1,2,3,4]:
    S=list(permutations(range(n)))
    cases=list(product(S,repeat=2))
    if n==4:cases=cases[::7]
    accepted=0
    for A,B in product(cases,repeat=2):
        f=transport(A,B)
        if f is not None:
            assert valid(A,B,f)
            accepted+=1
        assert (f is not None)==any(valid(A,B,g) for g in S)
    print("443 size, systems paired, accepted",n,len(cases)**2,accepted)
# Two triples of classes of size n, each pair linked by a matching.
# Compare every candidate for the three coordinate maps to the one-loop reduction.
for n in [2,3]:
    S=list(permutations(range(n)))
    e=S[0]
    def comp(a,b):return tuple(a[i] for i in b)
    def loop(a,b,c):return (comp(c,comp(b,a)),)
    allT=list(product(S,repeat=3))
    def relabel(T,F):
        return all(comp(F[(i+1)%3],a)==comp(b,F[i]) for i,(a,b) in enumerate(zip(T,target)))
    hits=0
    for T in allT:
        for target in [(e,e,x) for x in S]:
            f=transport(loop(*T),loop(*target))
            brute=any(relabel(T,F) for F in allT)
            assert brute==(f is not None)
            hits+=brute
    print("443 triangles, accepted",len(allT)*len(S),hits)
# Both generators have the same individual cycle types but equality is not preserved.
a,b=(1,0,2),(0,2,1)
assert transport((a,a),(a,b)) is None
