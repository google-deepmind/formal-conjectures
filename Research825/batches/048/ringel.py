"""ID 294. Ordered rooted cores, two close marked parents and arbitrary other quotas."""
from functools import lru_cache

from collections import Counter

@lru_cache(None)
def trees(n):
    if n==0:
        return [()]
    return [(s,)+t for i in range(n) for s in trees(i) for t in trees(n-1-i)]

def core(t):
    queue=[t]
    recorded=set()
    edges=[]
    y=-1
    for x,s in enumerate(queue):
        for v in s:
            if not v: # B has no leaves
                return None
            y+=1
            while x+y in recorded:
                y+=1
            ns=[x]+list(range(len(queue),len(queue)+len(v)))
            queue.extend(v)
            for u in ns:
                assert u+y not in recorded
                recorded.add(u+y)
                edges.append((u,y))
    a=len(queue)
    M=a+y
    F=M-len(edges)
    holes=sorted(set(range(1,M+1))-{M-z for z in recorded})
    assert len(holes)==F<=a-2
    assert not holes or (holes[0]>=2 and holes[-1]<=M-2)
    assert not holes or (F<=a-3 or holes[-1]<=M-3)
    return a,M,holes,[(u,M-y) for u,y in edges]

def quotas(a,L):
    if a==1:
        yield (L,)
    else:
        for i in range(L+1):
            for r in quotas(a-1,L-i):
                yield (i,)+r

def extend(A,L,info):
    a,M,holes,coreedges=info
    F=len(holes)
    n=M+L-F
    q=2*n+1
    parents=[i for i,h in enumerate(A) for _ in range(h)]
    if L<F or (F and parents[F-1]>=holes[0]):
        return False
    edges=coreedges+[(x,q+x-c) for x,c in zip(reversed(parents[:F]),holes)]
    edges += [(x,x+M+j) for j,x in enumerate(parents[F:],1)]
    if len({v for e in edges for v in e})!=n+1:
        return False
    assert len(edges)==n and all(0<=x<y<q for x,y in edges)
    assert {min(y-x,q-y+x) for x,y in edges}==set(range(1,n+1))
    return True

counts=Counter()
for m in range(2,9):
    for t in trees(m):
        info=core(t)
        if not info:
            continue
        a,M,holes,es=info
        counts['cores']+=1
        for slack in (0,-1):
            L=max(a-2,2*a-6)+slack
            if L<0:
                continue
            for A in quotas(a,L):
                if A[0]+A[1]<a-2:
                    continue
                ok=extend(A,L,info)
                if slack==0:
                    assert ok
                    counts['guaranteed']+=1
                elif not ok:
                    if not counts['blocked']:
                        print('294 blocked',es,holes,A)
                    counts['blocked']+=1
                else:
                    counts['short successes']+=1
print('294',sorted(counts.items()))
