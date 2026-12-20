"""ID 519. Verify the three-turn policy against every robber move."""
from itertools import permutations,combinations
def check(q,k,deleted):
    points=[(i,x) for i in range(k) for x in range(q)]
    anchors=[(i,0) for i in range(k)]
    lines={('B',a,b):[(i,(a*i+b)%q) for i in range(k)]
           for a in range(q) for b in range(q) if (a,b) not in deleted}
    adj={x:set() for x in points}
    for l,row in lines.items():
        adj[l]=set(row)
        for x in row:adj[x].add(l)
    assert min(len(adj[x]) for x in points)>=k
    assert all(len(adj[x]&adj[y])<=1 for x,y in combinations(points,2))
    def route(i,x):
        (l,)=adj[anchors[i]]&adj[x]
        return l
    def cover(c,l,skip=None):
        cops=[i for i in range(k) if i!=skip]
        dest=[x for x in lines[l] if skip is None or x not in adj[c[skip]]]
        assert len(cops)==len(dest)
        match=next(p for p in permutations(dest) if all(i!=x[0] for i,x in zip(cops,p)))
        new=list(c)
        for i,x in zip(cops,match):new[i]=route(i,x)
        if skip is not None:
            (new[skip],)=adj[c[skip]]&adj[l]
        assert all(u==v or v in adj[u] for u,v in zip(c,new))
        assert l in new or all(any(t==r or r in adj[t] for t in new) for r in adj[l])
        if skip is None:
            assert all(x in adj[new[i]] for i,x in zip(cops,match))
            new=list(match)
        assert all(any(t==r or r in adj[t] for t in new) for r in adj[l]|{l})
    for l in lines:cover(anchors,l)
    for x in points:
        if x in anchors:continue
        i=(x[0]+1)%k
        c=anchors.copy()
        c[i]=route(i,x)
        assert c[i] in adj[x] and c[i] in adj[anchors[i]]
        for l in adj[x]:
            if l!=c[i]:cover(c,l,i)
    return min(len(adj[x]) for x in points),len(lines)
for q,k in [(5,3),(7,3),(11,4),(13,6)]:
    for t in [0,q-k-1]:
        deleted={(a,b) for a in range(1,t+1) for b in range(q)
                 if all((a*i+b)%q for i in range(k))}
        deg,size=check(q,k,deleted)
        assert deg>k
        print('519 q,k,deleted,minimum point degree,vertices',q,k,len(deleted),deg,size+k*q)
