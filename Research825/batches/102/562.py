"""All six-vertex card types and all 64 binary extensions to seven vertices."""
from itertools import combinations, permutations
from collections import Counter

V = range(6)
pairs = list(combinations(V,2))
def relabel(p,x):
    return sum(((x>>i)&1)<<p[i] for i in V)
def adjacency(m):
    a=[[0]*6 for i in V]
    for k,(i,j) in enumerate(pairs):
        a[i][j]=a[j][i]=m>>k&1
    return a
def orbit(m):
    a=adjacency(m)
    for p in permutations(V):
        image=sum(a[p[i]][p[j]]<<k for k,(i,j) in enumerate(pairs))
        yield image,p
def multiply(a,b):
    return [sum(r*s for r,s in zip(row,b)) for row in a]
def dot(x,b):
    return sum(v*w for v,w in zip(x,b))

# Every isomorphism type is represented by its smallest 15-bit integer.
lookup={}
aut={}
for m in range(1<<15):
    if m in lookup: continue
    aut[m]=[]
    for h,p in orbit(m):
        lookup[h]=(m,p)
        if h==m:aut[m].append(p)
assert len(aut)==156
ext={}
for m in aut:
    for x in range(64):
        ext[m,x]=(m,min(relabel(p,x) for p in aut[m]))
stats={}
decks={}
counts=Counter()
for m in aut:
    a=adjacency(m)
    deg=list(map(sum,a))
    groups=[{} for _ in range(3)]
    def key(X):
        x=[X>>j&1 for j in V]
        t=sorted(deg[j] for j in V if x[j])
        w,u=[1]*6,x
        B,C=[],[]
        for _ in range(5):
            B.append(dot(x,w))
            C.append(dot(x,u))
            w,u=multiply(a,w),multiply(a,u)
        return tuple(t),tuple(B),tuple(C)
    keys=[key(x) for x in range(64)]
    for x,k in enumerate(keys):
        for i in range(3):
            groups[i].setdefault(k[:i+1],set()).add(ext[m,x])
    for x,k in enumerate(keys):
        unique=[len(groups[i][k[:i+1]])==1 for i in range(3)]
        counts.update(i for i in range(3) if unique[i])
        G=[row+[x>>j&1] for j,row in enumerate(a)]+[[x>>j&1 for j in V]+[0]]
        cards=[ext[m,x]]
        for j in V:
            p=[i for i in range(7) if i!=j]
            h=sum(G[p[s]][p[t]]<<l for l,(s,t) in enumerate(pairs))
            c,perm=lookup[h]
            cards.append(ext[c,relabel(perm,sum(G[j][p[i]]<<i for i in V))])
        canon=min(cards)
        deck=tuple(sorted(c for c,_ in cards))
        assert decks.setdefault(deck,canon)==canon
        stats[canon]=[old or b for old,b in zip(stats.get(canon,[False]*3),unique)]
assert len(stats)==len(decks)==1044
print(562,'9984 extensions unique up to card automorphisms',dict(counts))
print(562,'1044 graphs with at least one successful card',
      [sum(u[i] for u in stats.values()) for i in range(3)])

def cycle_trial(X):
    C=[[int((i-j)%12 in (1,11)) for j in range(12)] for i in range(12)]
    x=[int(i in X) for i in range(12)]
    A=[row+[v] for row,v in zip(C,x)]+[x+[0]]
    def deck_digest(i):
        D=[[a for j,a in enumerate(row) if i!=j] for k,row in enumerate(A) if i!=k]
        d=list(map(sum,D))
        return sorted((d[j],sum(e*t for e,t in zip(row,d))) for j,row in enumerate(D))
    b,w=x,[1]*12
    moments=[]
    for i in range(30):
        moments.append((dot(x,w),dot(x,b)))
        w,b=multiply(C,w),multiply(C,b)
    return moments,sorted(deck_digest(i) for i in range(13))

m1,d1=cycle_trial([0,1,4,6])
m2,d2=cycle_trial([0,1,3,7])
assert m1==m2 and d1!=d2
print(562,'C12 extensions share 30 moment pairs, distinct deck digests')
