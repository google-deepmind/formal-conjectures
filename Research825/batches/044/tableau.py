"""ID 271. Exact prefixed coloring extensions, Python standard library."""
from itertools import combinations_with_replacement
from collections import Counter

def rank(shape,k):
    # Min cut, taking i initial rows and j initial columns.
    return min(k*(i+j)+sum(max(0,w-j) for w in shape[i:])
               for i in range(len(shape)+1) for j in range(shape[0]+1))

def decompose(remaining,b):
    # Pad the row-symbol graph to a regular bipartite multigraph.
    n=1+max(max(S) for S in remaining)
    r=len(remaining)
    need=[b-sum(c in S for S in remaining) for c in range(n)]
    assert min(need)>=0
    graph=[Counter(S) for S in remaining]
    extra=[c for c,d in enumerate(need) for _ in range(d)]
    graph.extend(Counter(extra[j:j+b]) for j in range(0,len(extra),b))
    assert len(graph)==n
    for _ in range(b):
        match={}
        def add(i,seen):
            for c,count in graph[i].items():
                if count and c not in seen:
                    seen.add(c)
                    if c not in match or add(match[c],seen):
                        match[c]=i
                        return True
            return False
        for i in range(n):
            assert add(i,set())
        col=[None]*n
        for c,i in match.items():
            col[i]=c
            graph[i][c]-=1
        yield col[:r]

def extend(widths,base):
    r,s=len(widths),len(base[0])
    D=max(s,len(base))
    b=min(widths)-s
    a=[[D+(i+j)%max(r,s) for j in range(s)]+[None]*(w-s)
       for i,w in enumerate(widths)]
    free=[set(range(w))-set(row[:s]) for row,w in zip(a,widths)]
    for j in range(s+b,widths[0]):
        seen=set()
        for i,row in enumerate(a):
            if j<len(row):
                c=min(free[i]-seen)
                row[j]=c
                free[i].remove(c)
                seen.add(c)
    for j,col in enumerate(decompose(free,b),s):
        for i,c in enumerate(col):
            a[i][j]=c
    return a+base

def check(a):
    shape=list(map(len,a))
    assert all(len(set(row))==len(row) for row in a)
    for j in range(shape[0]):
        col=[row[j] for row in a if len(row)>j]
        assert len(set(col))==len(col)
    freq=Counter(c for row in a for c in row)
    assert max(freq)<shape[0]
    for k in range(shape[0]+1):
        assert sum(freq[c] for c in range(k))==rank(shape,k)

if __name__=="__main__":
    total=0
    for s in range(1,5):
        for h in range(s,6):
            base=[[(i+j)%h for j in range(s)] for i in range(h)]
            for r in range(1,6):
                L=h+max(r,s)
                for extra in combinations_with_replacement(range(3),r-1):
                    widths=[L+x for x in reversed((0,)+extra)]
                    check(extend(widths,base))
                    total+=1
    print("extensions",total)
    base=[[0],[1],[2]]
    for widths in ([6,5],[13,12],[27,26]):
        base=extend(widths,base)
        check(base)
    print("iterated",list(map(len,base)))
    for r,s,h in [(2,3,4),(4,2,3)]:
        L=h+max(r,s)-1
        k=h if r<=s else L
        cap=r*min(k,L)+s*min(k,h)
        true=rank([L]*r+[s]*h,k)
        assert cap>true
        print("short by one",r,s,h,k,cap,true)
