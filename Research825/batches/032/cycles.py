"""Enumerate normalized cyclic words for four chord triangles."""
from itertools import combinations
from collections import Counter

def words(w=(0,), used=frozenset()):
    if len(w) == 12:
        if w[-1] != 0 and (w[-1], 0) not in used:
            yield w
        return
    for v in range(min(4,max(w)+2)):
        if v != w[-1] and (w[-1],v) not in used and w.count(v)<3:
            yield from words(w+(v,),used|{(w[-1],v)})

def normalize(w):
    labels={}
    return tuple(labels.setdefault(t,len(labels)) for t in w)

def canonical(w):
    return min(normalize(v[i:]+v[:i]) for v in (w,w[::-1]) for i in range(len(w)))

def exchange(w):
    n=len(w)
    # Explore undirected Hamilton cycles once by fixing start and first/last order.
    adj=[{(i-1)%n,(i+1)%n}|{j for j in range(n) if w[i]==w[j] and i!=j} for i in range(n)]
    def walk(path,k):
        i=path[-1]
        if len(path)==n:
            if 0 in adj[i] and path[1]<i:
                yield k+(w[i]==w[0])
        else:
            for j in adj[i]:
                if j not in path:
                    yield from walk(path+[j],k+(w[i]==w[j]))
    return Counter(walk([0],0))

raw=list(words())
reps=sorted(set(map(canonical,raw)))
print(len(raw),len(reps))
for w in reps:
    print(''.join(map(str,w)),exchange(w))
    a=exchange(w)
    assert a[0]==1 and a[1]==a[2]==0 and a[3]==10
    for s in range(4):
        for deleted in combinations(range(12),s):
            live=set(range(12))-set(deleted)
            seen={min(live)}
            while True:
                more={j for j in live if any(w[i]==w[j] or (j-i)%12 in (1,11) for i in seen)}
                if seen==more: break
                seen=more
            assert seen==live
assert len(raw)==128 and len(reps)==6

# Larger Euler tours. Count successful unordered triples directly by cutting and rejoining.
from random import Random
rng=Random(210)
for d in range(4,14):
    for _ in range(12):
        out=[[j for j in range(d) if i!=j] for i in range(d)]
        for row in out: rng.shuffle(row)
        stack=[0]
        w=[]
        while stack:
            row=out[stack[-1]]
            if row: stack.append(row.pop())
            else: w.append(stack.pop())
        w.pop()
        n=d*(d-1)
        pos={(w[i],w[(i+1)%n]):i for i in range(n)}
        assert len(pos)==n
        count=0
        for a,b,c in combinations(range(d),3):
            for mask in range(8):
                cut=sorted(pos[(u,v) if mask>>i&1 else (v,u)]
                           for i,(u,v) in enumerate(((a,b),(b,c),(c,a))))
                count+=all(w[(j+1)%n]!=w[k] for j,k in zip(cut,cut[1:]+cut[:1]))
        assert 3*count==(2*d-3)*(d-1)*(d-2)
    print('210 classes',d,'reroutings per tested tour',count)
