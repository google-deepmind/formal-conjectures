"""ID 262. Exhaust ordered rooted cores with the first child as second hub."""
from itertools import combinations
from collections import Counter

def trees(n):
    if n==0:
        yield ()
    for k in range(n):
        for left in trees(k):
            for right in trees(n-1-k):
                yield (left,)+right

def core(t):
    children=[]
    def visit(s):
        i=len(children)
        children.append([])
        for u in s:
            children[i].append(visit(u))
        return i
    visit(t)
    b=children[0][0]
    adj=[v.copy() for v in children]
    for i,ns in enumerate(children):
        for j in ns:
            adj[j].append(i)
    A={0}
    for i,ns in enumerate(children):
        if i not in A:
            A.update(ns)
    u,v=(0,b) if 2*len(A)<=len(adj) else (b,0)
    x={u:0}
    y={}
    seen=set()
    test=0
    queue=[u]
    for i in queue:
        for j in sorted(adj[i],key=lambda j:j!=v):
            if j in y:
                continue
            while x[i]+test in seen:
                test+=1
            y[j]=test
            seen.add(x[i]+test)
            for k in adj[j]:
                if k!=i:
                    x[k]=len(x)
                    queue.append(k)
                    seen.add(x[k]+test)
            test+=1
    M=len(x)+test-1
    f={**x,**{j:M-y[j] for j in y}}
    assert (f[u],f[v])==(0,M)
    edges=[(f[i],f[j]) for i,ns in enumerate(children) for j in ns]
    m=len(edges)
    assert M<=m+len(x)-1 and len(set(f.values()))==m+1
    assert len({abs(i-j) for i,j in edges})==m
    return edges,M,len(x)

def assign(edges,M,L,h):
    n=len(edges)+L
    q=2*n+1
    used={abs(i-j) for i,j in edges}
    U=set(range(1,n+1))-used
    assert len(U)==L
    singles=[]
    pairs=[]
    for c in sorted(U):
        d=q-M-c
        if d==c or d not in U:
            singles.append(c)
        elif c<d:
            pairs.append((c,d))
    inward=[]
    if not singles and h%2:
        # Split one reflected pair and send one of the leaves inward.
        occupied={i for e in edges for i in e}
        for c,d in pairs+[(b,a) for a,b in pairs]:
            if c not in occupied or M-d not in occupied:
                break
        else:
            return None
        pairs.remove(tuple(sorted((c,d))))
        if c not in occupied:
            inward=[(0,c),(M,M+d)]
        else:
            inward=[(0,q-c),(M,M-d)]
        U=U-{c,d}
        h-=1
    k=min(len(pairs),h//2)
    left={c for pair in pairs[:k] for c in pair}|set(singles[:h-2*k])
    assert len(left)==h
    new=edges+inward+[(0,q-c) for c in left]+[(M,M+c) for c in U-left]
    assert len({i for e in new for i in e})==n+1
    shifted={tuple(sorted(((i+t)%q,(j+t)%q))) for i,j in new for t in range(q)}
    assert shifted==set(combinations(range(q),2))
    return 2 if inward else 1

if __name__=="__main__":
    stats=Counter()
    for m in range(1,9):
        for t in trees(m):
            edges,M,a=core(t)
            stats['cores']+=1
            for L in (a-1,a):
                gap=m+L-M
                lifted=[(i+gap*(i>=a),j+gap*(j>=a)) for i,j in edges]
                for h in range(L+1):
                    if h%2 and (L-h)%2:
                        result=assign(lifted,m+L,L,h)
                        if not result:
                            if not stats['blocked']:
                                print("first blocked",edges,M,L,h)
                            stats['blocked']+=1
                            stats["blocked at equality" if L==a-1 else "blocked with slack"]+=1
                            if L==a-1 and stats["blocked at equality"]==1: print("first tight",edges,M,L,h)
                        else:
                            stats['rescues' if result==2 else 'odd extras']+=1
                    else:
                        assert assign(lifted,m+L,L,h)
                        stats['guaranteed']+=1
    print(stats)
