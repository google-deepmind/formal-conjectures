"""ID 488. Compare star extension cuts with explicit colorings. Python 3."""
from itertools import combinations, product
from collections import Counter

def forest(n,E):
    d=[0]*n
    comp=list(range(n))
    for u,v in E:
        if comp[u]==comp[v] or d[u]==2 or d[v]==2:
            return None
        d[u]+=1
        d[v]+=1
        comp=[comp[u] if c==comp[v] else c for c in comp]
    return d,comp

def cut(witness,neigh):
    for s in range(1,len(neigh)+1):
        for X in combinations(neigh,s):
            total=sum(min(2,len({c[v] for v in X if d[v]<2})) for d,c in witness)
            if total<s:
                deficit=sum(2-d[v] for d,c in witness for v in X)
                assert deficit<=2*s*((s-1)//2)+2*((s-1)%2)
                return False
    return True

def brute(n,classes,neigh):
    for cols in product(range(len(classes)),repeat=len(neigh)):
        if all(forest(n+1,E+[(v,n) for v,i in zip(neigh,cols) if i==j])
               for j,E in enumerate(classes)):
            return True
    return False

def run(n,k):
    total=Counter()
    pairs=list(combinations(range(n),2))
    for label in product(range(k+1),repeat=len(pairs)):
        classes=[[e for e,l in zip(pairs,label) if l==j] for j in range(k)]
        w=[forest(n,E) for E in classes]
        if not all(w):
            continue
        deg=[sum(d[v] for d,c in w) for v in range(n)]
        if max(deg)>2*k-1:continue
        for size in range(1,min(n,2*k-1)+1):
            for N in combinations(range(n),size):
                if any(deg[v]>=2*k-1 for v in N):continue
                ok=cut(w,N)
                assert ok==brute(n,classes,N)
                total['tested']+=1
                if ok:continue
                total['blocked']+=1
                assert size>=3
                if size!=3:continue
                total['triples']+=1
                assert all(deg[v]==2*k-2 for v in N)
                a,=[j for j,(d,c) in enumerate(w) if all(d[v]==0 for v in N)]
                for j,E in enumerate(classes):
                    for u,x in E:
                        if x in N: u,x=x,u
                        if u in N and w[a][0][x]<2:
                            assert j!=a
                            moved=[L[:] for L in classes]
                            moved[j].remove(tuple(sorted((u,x))))
                            moved[a].append((u,x))
                            moved[j].append((u,n))
                            moved[a].extend((v,n) for v in N if v!=u)
                            assert all(forest(n+1,L) for L in moved)
                            total['repaired']+=1
                            break
                    else:continue
                    break
    print("488 old vertices",n,"colors",k,sorted(total.items()))

run(5,2)
run(4,3)

# A fixed coloring for which changing just one old edge never suffices.
N=(0,1,2)
old=[list(zip(range(3,10),range(4,11))),[(i,4+2*i+j) for i in N for j in (0,1)]]
assert all(forest(11,E) for E in old) and not brute(11,old,N)
changes=[]
for a in range(2):
    for e in old[a]:changes.append((a,e))
for q in (1,2):
    count=0
    for M in combinations(changes,q):
        changed=[L[:] for L in old]
        for j,e in M:
            changed[j].remove(e)
            changed[1-j].append(e)
        if brute(11,changed,N):
            count+=1
    print("488 old edges changed",q,"extensible",count)
    assert (count==0)==(q==1)
