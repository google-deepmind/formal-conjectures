"""Generate unlabeled finite trees by adding leaves and reducing rooted codes."""
from collections import Counter

def extend(T, r):
    A=list(T)
    A[r]=A[r]+(len(A),)
    A.append((r,))
    return tuple(A)

def rooted(T,r,parent=-1):
    return tuple(sorted(rooted(T,v,r) for v in T[r] if v!=parent))

def unrooted(T):
    return min(rooted(T,r) for r in range(len(T)))

def solve(T,r):
    n=len(T)
    labels=[-1]*n
    labels[r]=0
    at=[-1]*n
    at[0]=r
    edges=[(u,v) for u in range(n) for v in T[u]]
    def dfs(k):
        if k==0: return tuple(labels)
        for i in range(n-k):
            j=i+k
            a,b=at[i],at[j]
            if a>=0 and b>=0:
                choices=((a,b),) if b in T[a] else ()
            elif a>=0:
                choices=((a,v) for v in T[a] if labels[v]<0)
            elif b>=0:
                choices=((u,b) for u in T[b] if labels[u]<0)
            else:
                choices=((u,v) for u,v in edges if labels[u]<0 and labels[v]<0)
            for u,v in choices:
                at[i],at[j]=u,v
                labels[u],labels[v]=i,j
                f=dfs(k-1)
                if f: return f
                at[i],at[j]=a,b
                if a<0: labels[u]=-1
                if b<0: labels[v]=-1
    f=dfs(n-1)
    if f:
        assert f[r]==0 and sorted(f)==list(range(n))
        assert sorted(abs(f[u]-f[v]) for u in range(n) for v in T[u] if u<v)==list(range(1,n))
    return f

trees=[((),)]
for n in range(1,12):
    cnt=Counter()
    for T in trees:
        reps={rooted(T,r):r for r in range(n)}
        for r in reps.values():
            A=T
            for k in range(2):
                if solve(A,r):
                    cnt[k]+=1
                    if n==6 and k==1: print("442 blocked root on six vertices",T,r,"extended witness",solve(A,r))
                    break
                A=extend(A,r)
            else: raise AssertionError((n,T,r))
    assert sum(cnt.values())==[0,1,1,2,4,9,20,48,115,286,719,1842][n]
    print("442",n,len(trees),cnt,flush=True)
    if n<11:
        trees=list({unrooted(A):A for T in trees for r in range(n) for A in [extend(T,r)]}.values())

# Independent check of the minimal blocked root.
from itertools import permutations
E=[(0,1),(1,2),(1,3),(3,4),(4,5)]
for p in permutations(range(1,6)):
    f=p[:3]+(0,)+p[3:]
    assert sorted(abs(f[u]-f[v]) for u,v in E)!=list(range(1,6))
E.append((3,6))
f=[1,6,5,0,4,2,3]
root=3
for b in (1,4,1,7,2,9):
    assert f[root]==0
    for _ in range(b):
        E.append((root,len(f)))
        f.append(len(f))
    root=len(f)-1
    f=[root-x for x in f]
    assert sorted(f)==list(range(root+1))
    assert sorted(abs(f[u]-f[v]) for u,v in E)==list(range(1,root+1))
print("442 extended witness size",len(f))
