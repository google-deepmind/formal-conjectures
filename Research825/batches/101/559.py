"""Distance obstruction to a cyclic order on 43 vertices."""
from itertools import combinations
from collections import Counter
N=43
k=N//2
B=1<<k
def differences(S):
    c=Counter()
    for u,v in combinations(S,2):
        j=abs(v-u)
        c[min(j,N-j)-1]+=1
    return c
scores=bytearray([9])*B
for tail in combinations(range(1,N),4):
    if tail[0]>8 or min(tail[1]-tail[0],tail[2]-tail[1],tail[3]-tail[2],43-tail[3])<tail[0]: continue
    c=differences((0,)+tail)
    d=sum(1<<j for j in c)
    scores[d]=min(scores[d],max(c.values()))
def propagate(scores):
    for i in range(k):
        z=1<<i
        for start in range(z,B,2*z):
            for y in range(start,start+z):
                if scores[y^z]<scores[y]:
                    scores[y]=scores[y^z]
propagate(scores)
hist=Counter()
for t in range(B//2):
    a,b=scores[t],scores[B-1-t]
    hist[min(a,b),max(a,b)]+=1
print(hist)
assert sum(hist.values())==B//2
assert all(a<=3 or (a,b)==(4,9) for a,b in hist)
def dist(x,y):
    return min(abs(x-y),N-abs(x-y))
T={2,3,4,5,6,8,9,13,14,15,21}
orbit={sum(1<<(dist(0,j*d%N)-1) for d in T) for j in range(1,N)}
assert len(orbit)==hist[4,9]==21
assert all(scores[m]==4 and scores[B-1-m]==9 for m in orbit)
assert {2,4,6,8}<=T
counts=Counter()
for tri in combinations([v for v in range(N) if v not in (0,2)],3):
    D=[dist(x,y) for x,y in combinations((0,2)+tri,2)][1:]
    if T.isdisjoint(D):
        counts.update(D)
assert sum(counts.values())==81 and max(counts.values())==22
print(559,'repair incidences',sorted(counts.items()))
