"""ID 495. Exact witnesses for the rational-rank reduction. Python 3."""
from itertools import product,combinations
from collections import Counter
from math import gcd

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det(a,b,c):
    return dot(a,(b[1]*c[2]-b[2]*c[1],b[2]*c[0]-b[0]*c[2],b[0]*c[1]-b[1]*c[0]))

def directions(m):
    for v in product(range(-m,m+1),repeat=3):
        if v>(0,0,0) and gcd(*v)==1:
            yield v

def certificate(rows):
    for m in range(1,13):
        for v in directions(m):
            if max(map(abs,v))!=m:
                continue
            speeds={abs(dot(a,v)) for a in rows}
            if 0 in speeds or len(speeds)>3:
                continue
            for d in range(2,2*max(speeds)+1):
                for t in range(1,d):
                    if all(4*min(t*s%d,-t*s%d)>=d for s in speeds):
                        return v,t,d
    raise AssertionError(rows)

hist=Counter()
rank2=0
for rows in combinations(directions(1),5):
    if not any(det(*a) for a in combinations(rows,3)):
        rank2+=1
        continue
    v,t,d=certificate(rows)
    residues=[dot(a,v) for a in rows]
    assert 0 not in residues and len(set(map(abs,residues)))<=3
    assert all(4*min(t*x%d,-t*x%d)>=d for x in residues)
    hist[max(map(abs,v))]+=1
print('495 rank three',sum(hist.values()),'lower rank excluded',rank2,'heights',sorted(hist.items()))
assert sum(hist.values())+rank2==1287
