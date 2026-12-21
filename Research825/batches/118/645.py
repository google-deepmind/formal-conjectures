"""Finite check of a sufficient condition for Tuza's inequality. Standard Python."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def edge(u,v):
    return tuple(sorted((u,v)))
def triangle(a,b,c):
    return frozenset((edge(a,b),edge(a,c),edge(b,c)))
def verts(t):
    return {v for e in t for v in e}

@lru_cache(None)
def packing(T):
    if not T: return ()
    t=min(T,key=sorted)
    a=packing(T-{t})
    b=(t,)+packing(frozenset(s for s in T if not s&t))
    return max(a,b,key=len)
@lru_cache(None)
def cover(T):
    if not T: return 0
    return 1+min(cover(frozenset(s for s in T if e not in s))
                 for e in min(T,key=sorted))
def certify(T,P):
    U=frozenset().union(*P)
    assert all(t&U for t in T)
    D={}
    choices={}
    for p in P:
        W=[t for t in T if len(t&U)==1 and t&p]
        if not W: continue
        F=p & frozenset().union(*W)
        assert len(F)==1
        D[p]=next(iter(F))
        choices[p]=sorted(W,key=sorted)
    B=set(P)-set(D)
    order=[]
    while B:
        for p in sorted(B,key=sorted):
            hazards={next(iter(t&p)) for t in T-set(P) if t&p and
                     all(not (q&t) for q in B-{p})}
            if len(hazards)<=2:
                order.append((p,min(p-hazards)))
                B.remove(p)
                break
        else: return 'core'
    for W in product(*choices.values()):
        for heads in product(*D.values()):
            spokes=[edge(h,next(iter(verts(w)-verts(p))))
                    for p,w,h in zip(D,W,heads)]
            if len(set(spokes))<len(spokes):continue
            omit={next(e for e in p if h in e and e!=D[p]) for p,h in zip(D,heads)}
            omit.update(e for _,e in order)
            C=U-omit
            assert len(C)==2*len(P) and all(t&C for t in T)
            return 'pass'
    return 'spokes'

def allocation(T,P):
    # Cover all residual triangles by assigning one packed edge per triangle.
    U=frozenset().union(*P)
    mandatory=frozenset().union(*(t&U for t in T if len(t&U)==1))
    slots=[(p,i) for p in P for i in range(2-len(p&mandatory))]
    R=sorted((t for t in T-set(P) if not t&mandatory),key=sorted)
    owner={}
    def augment(t,seen):
        for s in slots:
            if s in seen or not t&s[0]: continue
            seen.add(s)
            if s not in owner or augment(owner[s],seen):
                owner[s]=t
                return True
        return False
    if not all(augment(t,set()) for t in R):return False
    C=set(mandatory)
    for (p,i),t in owner.items():
        C.update(p&t)
    for p in P:
        if not p&C:C.add(min(p))
    assert len(C)<=2*len(P) and all(t&C for t in T)
    return True

for n in range(7):
    E=list(combinations(range(n),2))
    ts=[triangle(*t) for t in combinations(range(n),3)]
    fours=[frozenset(combinations(t,2)) for t in combinations(range(n),4)]
    stats=Counter()
    for mask in range(1<<len(E)):
        G={e for k,e in enumerate(E) if mask>>k&1}
        if any(f<=G for f in fours):continue
        T=frozenset(t for t in ts if t<=G)
        P=packing(T)
        assert cover(T)<=2*len(P)
        stats[certify(T,P),allocation(T,P)]+=1
    print(645,n,sorted(stats.items()))
# A cone over K_{r,s}, with a separate leaf triangle on every bipartite edge.
for r,s in [(2,2),(2,3),(2,12)]:
    A=list(product(range(r),range(r,r+s)))
    P=tuple(triangle(u,v,r+s+j+1) for j,(u,v) in enumerate(A))
    T=frozenset(P)|frozenset(triangle(u,v,r+s) for u,v in A)
    if s<12:
        ans=certify(T,P)
        assert ans==('pass' if s==2 else 'spokes')
    else:
        assert len(P)>r+s
        ans='spokes by counting'
    assert allocation(T,P)
    print(645,'cone',r,s,ans,'allocation succeeds')
# The allocation alone is insufficient even when a cover of size nu exists.
for n in (3,4,5):
    T=frozenset(triangle(i,n+j,2*n+k) for i,j,k in product(range(n),repeat=3))
    P=tuple(triangle(i,n+j,2*n+(i+j)%n) for i,j in product(range(n),repeat=2))
    C=frozenset(edge(i,n+j) for i,j in product(range(n),repeat=2))
    assert len(frozenset().union(*P))==3*len(P)
    assert len(C)==len(P)==n**2 and all(t&C for t in T)
    ok=allocation(T,P)
    assert ok==(n==3)
    print(645,'balanced tripartite',n,'allocation',ok,'cover',len(C))

# Independent extension by vertex augmentation, up to isomorphism.
from itertools import permutations
def canonical(graph):
    n=len(graph)
    colors=tuple(x.bit_count() for x in graph)
    while True:
        tags=[(colors[i],tuple(sorted(colors[j] for j in range(n) if x>>j&1)))
              for i,x in enumerate(graph)]
        palette={tag:k for k,tag in enumerate(sorted(set(tags)))}
        labels=tuple(palette[t] for t in tags)
        if len(set(labels))==len(set(colors)):break
        colors=labels
    blocks=[[i for i in range(n) if labels[i]==c] for c in range(len(palette))]
    # Permute just within invariant classes, then minimize adjacency rows.
    def code(order):
        return tuple(sum(1<<j for j,v in enumerate(order) if graph[u]>>v&1) for u in order)
    return min(code(sum(p,())) for p in product(*(permutations(b) for b in blocks)))

reps={()}
for n in range(1,9):
    more=set()
    stats=Counter()
    for g in sorted(reps):
        # A new four-clique would consist of the new vertex and an old triangle.
        forbidden=[(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(range(n-1),3)
                   if (g[i]>>j)&(g[j]>>k)&(g[i]>>k)&1]
        for m in range(1<<(n-1)):
            if any(m&f==f for f in forbidden):continue
            h=tuple(x|(((m>>i)&1)<<(n-1)) for i,x in enumerate(g))+(m,)
            # It suffices to add a vertex of maximum degree.
            if max(x.bit_count() for x in h)>m.bit_count():continue
            more.add(canonical(h))
    reps=more
    for g in sorted(reps):
        T=frozenset(triangle(i,j,k) for i,j,k in combinations(range(n),3)
                    if (g[i]>>j)&(g[j]>>k)&(g[i]>>k)&1)
        P=packing(T)
        assert cover(T)<=2*len(P)
        stats[certify(T,P),allocation(T,P)]+=1
    print(645,'unlabelled',n,len(reps),sorted(stats.items()))
