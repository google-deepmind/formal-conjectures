"""Small-support classification for 494. All pairs reduce to at most six coordinates."""
from itertools import combinations, product
from collections import Counter
n=6
rows=list(product((0,1), repeat=n))
bad={}
levels=Counter()
for a in product((-1,0,1), repeat=n):
    F={x for x in rows if sum(u*v for u,v in zip(x,a)) not in (0,1)}
    if 8*(len(rows)-len(F))>5*len(rows):
        levels[sum(map(abs,a))]+=1
        if F:
            assert len(F)==16
            bad[a]=F
print("forms by support",sorted(levels.items()))
pairs=Counter(len(bad[a]|bad[b]) for a,b in combinations(bad,2))
print("union sizes", sorted(pairs.items()))
assert min(pairs)==24
for r in range(3,13):
    V=[x for x in product((0,1),repeat=r) if x[0]+x[1]<=1 and x[0]+x[2]<=1]
    cols=set(zip(*V))
    assert len(V)*8==5*(1<<r) and len(cols)==r
    assert all(tuple(int(i==j) for j in range(r)) in V for i in range(r))
    cols.update(tuple(x[0]+x[i] for x in V) for i in (1,2))
    cols.add((0,)*len(V))
    assert len(cols)==r+3
print("boundary witnesses ranks 3 through 12")
