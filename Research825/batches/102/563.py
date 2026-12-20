"""One-card necessary tests and exact deck enumeration on seven vertices."""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

n=7
edges=list(combinations(range(n),2))
P=range(len(edges))
ix={(a,b):i for i,(u,v) in enumerate(edges) for a,b in [(u,v),(v,u)]}
def support(g):
    return [i for i in P if (g>>i)&1]

# Factor all labelled graphs into orbits, retaining isolated vertices.
def table(bits):
    t=[0]
    for b in bits:
        t += [u|b for u in t]
    return t
perm=[]
for p in permutations(range(n)):
    bits=[1<<ix[p[x],p[y]] for x,y in edges]
    perm.append((table(bits[:7]),table(bits[7:14]),table(bits[14:])))
def orbits():
    rep=[-1]*(1<<21)
    for g in range(1<<21):
        if rep[g]!=-1: continue
        a,b,c=g&127,(g>>7)&127,g>>14
        for A,B,C in perm:
            rep[A[a]|B[b]|C[c]]=g
    return rep
rep=orbits()
assert -1 not in rep and len(set(rep))==1044

@lru_cache(None)
def sig(g):
    A=[[] for _ in range(n)]
    for i in support(g):
        a,b=edges[i]
        A[a].append(b)
        A[b].append(a)
    d=tuple(sorted(map(len,A)))
    B=[[int(i==j) for j in range(n)] for i in range(n)]
    tr=[]
    total=[]
    for k in range(1,g.bit_count()):
        B=[[sum(map(row.__getitem__,col)) for col in A] for row in B]
        tr.append(sum(B[i][i] for i in range(n)))
        total.append(sum(map(sum,B)))
    return d,tuple(tr),tuple(total)

success=Counter()
decks={}
examples=[]
for g in sorted(set(rep)):
    E=support(g)
    if len(E)<3:continue
    cards=[g^(1<<i) for i in E]
    deck=tuple(sorted(rep[c] for c in cards))
    if deck in decks:
        assert len(E)==3
        print(563,'three-edge collision',decks[deck],g)
    decks[deck]=g
    if len(E)<4:continue
    required=sig(g)
    worst=[]
    for c in cards:
        options={rep[c|(1<<i)] for i in P if not (c>>i)&1}
        counts=[]
        for j in range(3):
            options={t for t in options if sig(t)[j]==required[j]}
            assert g in options
            counts.append(len(options))
        worst.append(counts)
    best=list(map(min,zip(*worst)))
    for i,b in enumerate(best):
        success[i]+=int(b==1)
    if best[1]>1:print(563,"needs totals",g,best)
    if best[-1]>1:examples.append(g)
    success[3]+=1
print(563,'degree, +trace, +total, all',*[success[i] for i in range(4)],'unresolved',examples)
