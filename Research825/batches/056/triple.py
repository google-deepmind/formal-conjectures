"""332: sharpness construction and independent exhaustive completion test."""
from itertools import combinations

def check(a,b):
    # Four cycles followed by s0..s3 and c0,c1.
    S=2*(a+b)
    n=S+6
    edges={}
    def add(i,j,col):
        e=tuple(sorted((i,j)))
        assert i!=j and e not in edges
        edges[e]=col
    for i in range(4):
        add(S+i,S+4+i%2,0)
    add(S+4,S+5,3)
    for x,l,color in [(0,a,1),(2*a,b,2)]:
        for i in range(2):
            u=x+i*l
            for j in range(l):
                add(u+j,u+(j+1)%l,3-color if j==0 else 0)
            for j in range(2):
                add(u+j,S+2*i+j,color)
        for j in range(2,l):
            add(x+j,x+l+j,3)
    adj=[[] for i in range(n)]
    for (i,j),v in edges.items():
        adj[i].append((j, v))
        adj[j].append((i, v))
    for ne in adj:
        assert len(ne)==3
        for c in (1,2):
            assert sum(bool(v&c) for j,v in ne)==1

    def parts(c):
        unseen=set(range(n))
        ans=[]
        while unseen:
            Q=[unseen.pop()]
            for i in Q:
                for j,v in adj[i]:
                    if v&c != c and j in unseen:
                        unseen.remove(j)
                        Q.append(j)
            ans.append(Q)
        return ans
    assert len(parts(3))==1
    for c,l in [(1,a),(2,b)]:
        blocks=parts(c)
        assert sorted(map(len,blocks))==sorted([l,l,n-2*l])
        cuts=[]
        for k in range(1,len(blocks)):
            for sub in combinations(blocks,k):
                T=set().union(*sub)
                if len(T)%2:
                    cuts.append(sum((i in T)!=(j in T) for i,j in edges))
        assert min(cuts)==l
    assert sum(v==3 for v in edges.values())==a+b-3
    if n>34:
        return
    def solve(left,mask):
        if not left:
            yield mask
            return
        i=min(left)
        for j,v in adj[i]:
            if j in left:
                yield from solve(left-{i,j},mask | (1<<(i*n+j)))
    matches=list(solve(set(range(n)),0))
    I=sum(1<<(i*n+j) for (i,j),v in edges.items() if v==3)
    assert all(m&I for m in matches)
    good=next((x,y,z) for x,y,z in combinations(matches,3) if not x&y&z)
    print("332 a,b,vertices,PM count,min hits,FR witness",a,b,n,len(matches),
          min((m&I).bit_count() for m in matches),*[matches.index(m) for m in good])
for a in range(3,18,2):
    for b in range(a,18,2):
        check(a,b)
