"""ID 164. Explicit integral intertwiner and permutation-character identity."""
from itertools import permutations, combinations

V=tuple(range(4))
edges=tuple(frozenset(e) for e in combinations(V,2))
axes=tuple(frozenset((e, frozenset(V)-e)) for e in edges if 0 in e)
G=[p for p in permutations(V) if sum(p[i]>p[j] for i,j in combinations(V,2))%2==0]
M=[[1]*4+[0]*3]+[[int(i in e) for i in V]+[int(e in a) for a in axes] for e in edges]
def det(A):
    if not A:
        return 1
    return sum((-1)**j*t*det([row[:j]+row[j+1:] for row in A[1:]])
               for j,t in enumerate(A[0]) if t)

assert len(G)==12
assert det(M)!=0
print("164 matrix determinant",det(M))
counts={}
for p in G:
    def move(e):
        return frozenset(p[i] for i in e)
    rows=[0]+[1+edges.index(move(e)) for e in edges]
    cols=list(p)+[4+axes.index(frozenset(map(move,a))) for a in axes]
    assert all(M[i][j]==M[rows[i]][cols[j]] for i in range(7) for j in range(7))
    a=sum(cols[j]==j for j in range(4,7))
    b=sum(cols[j]==j for j in range(4))
    c=sum(rows[i]==i for i in range(1,7))
    assert a+b-c==1
    counts[a,b,c]=counts.get((a,b,c),0)+1
assert counts=={(3,4,6):1,(3,0,2):3,(0,1,0):8}
print("164 fixed triples and multiplicities",sorted(counts.items()))
