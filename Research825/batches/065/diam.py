"""ID 379. Exhaustive worst undirected diameters, no external group library."""
from itertools import permutations
from collections import Counter
from math import factorial

def check(n):
    point = tuple(range(n))
    allperms = list(permutations(point))
    def even(g):
        return sum(g[i]>g[j] for j in point for i in range(j))%2==0
    G = [g for g in allperms if even(g)]
    N = len(G)
    assert 2*N==factorial(n)
    index = {g:i for i,g in enumerate(G)}
    mul = [[index[tuple(g[j] for j in h)] for h in G] for g in G]
    inv = [row.index(0) for row in mul]
    reps = [i for i in range(1,N) if i<=inv[i]]
    def conj(h,g):
        t = [0]*n
        for i in point:
            t[h[i]]=h[g[i]]
        x = index[tuple(t)]
        return min(x,inv[x])
    actions = [{i:conj(h,G[i]) for i in reps} for h in allperms]
    least = {i:min(a[i] for a in actions) for i in reps}
    sends = {i:[a for a in actions if a[i]==least[i]] for i in reps}
    def canonical(T):
        if not T:
            return ()
        m = min(least[i] for i in T)
        return min(tuple(sorted(a[x] for x in T)) for i in T if least[i]==m for a in sends[i])

    def bfs(T):
        steps = sorted(set(T)|{inv[x] for x in T})
        seen = {0}
        layer = [0]
        depth = -1
        while layer:
            depth += 1
            new = []
            for g in layer:
                row = mul[g]
                for x in steps:
                    u = row[x]
                    if u not in seen:
                        seen.add(u)
                        new.append(u)
            layer = new
        return seen, depth

    sizes = {():1}
    frontier = {():{0}}
    hist = Counter()
    best = (-1,())
    while frontier:
        candidates = set()
        for T,H in frontier.items():
            for i in reps:
                if i not in H:
                    candidates.add(canonical(T+(i,)))
        frontier = {}
        for T in sorted(candidates):
            parents = [canonical(T[:k]+T[k+1:]) for k in range(len(T))]
            if any(U not in sizes for U in parents):
                continue
            H,d = bfs(T)
            if any(sizes[U]==len(H) for U in parents):
                continue
            sizes[T]=len(H)
            if len(H)==N:
                hist[len(T),d]+=1
                best = max(best,(d,T))
            else:
                frontier[T]=H
    print('degree,order,inverse classes,irredundant spanning orbits,max',n,N,len(reps),sum(hist.values()),best[0])
    print('one-line images',*[G[i] for i in best[1]])
    print('histogram (size,diameter):orbits',sorted(hist.items()))

for degree in range(3,7):
    check(degree)

def rotation_example(n):
    assert n%4 == 1
    e = tuple(range(n))
    rev = tuple(-i%n for i in e)
    dist = {e:0}
    queue = [e]
    for g in queue:
        # Right multiplication by rotation and its inverse, then local cycle and its inverse.
        for h in (g[1:]+g[:1],g[-1:]+g[:-1],g[1:3]+g[:1]+g[3:],g[2:3]+g[:2]+g[3:]):
            if h not in dist:
                dist[h]=1+dist[g]
                queue.append(h)
    assert len(dist)==factorial(n)//2
    lower = ((n-1)//2)**2-1
    assert lower<=dist[rev]<=max(dist.values())<=3*n*n
    print('degree, reflection lower, reflection exact, pair diameter',n,lower,dist[rev],max(dist.values()))

rotation_example(5)
rotation_example(9)
