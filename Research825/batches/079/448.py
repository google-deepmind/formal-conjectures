"""ID 448. Labelled cyclic clique sizes and explicit path certificates."""
from itertools import combinations

def profiles(n,q):
    # At most q-2 total deficit. Close the cycle at the final step.
    def go(a,left):
        if len(a)==n:
            if 0<=q-a[0]-a[-1]<=left:
                yield a
            return
        for d in range(min(left+1,q-a[-1])):
            yield from go(a+[q-a[-1]-d],left-d)
    for r in range(1,q):
        yield from go([r],q-2)

def model(a,k):
    n=len(a)
    for s in range(n):
        for d in (1,-1):
            b=[a[(s+d*i)%n] for i in range(n)]
            if b[0]+b[1]!=k-1 or min(b[3:])<b[0]:
                continue
            branches=[(i,j) for i in (0,1) for j in range(b[i])]+[(2,0)]
            assert len(set(branches))==k
            used=set(branches)
            for x,y in combinations(branches,2):
                mids=[(i,x[1]) for i in range(n-1,2,-1)] if x[0]==0 and y[0]==2 else []
                for i,j in mids:
                    assert 0<=j<b[i] and (i,j) not in used
                    used.add((i,j))
                path=[x]+mids+[y]
                assert all(u!=v and (u[0]-v[0])%n in (0,1,n-1)
                           for u,v in zip(path,path[1:]))
            return True
    return False

for k in (5,6):
    for n in range(5,16,2):
        N=0
        for a in profiles(n,k-1):
            assert sum(a)>(n//2)*(k-1)
            assert model(a,k)
            N+=1
        print("448 k, cycle length, labelled path models",k,n,N)
assert not model([3]*5,8)
