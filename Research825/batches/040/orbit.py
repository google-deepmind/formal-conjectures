"""ID 247. Orbit traces from all 3-color quotients of cyclic 8-space."""
from itertools import product
from collections import Counter
m=8
stats=Counter()
separating=Counter()
for word in product(range(3),repeat=m):
    if len(set(word))<3:
        continue
    for U in ((0,), (0,1), (0,4), (0,1,3)):
        traces=[tuple(sum(1<<j for j,u in enumerate(U) if word[(u+r)%m]==c)
                      for c in range(3)) for r in range(m)]
        seen={}
        for i,key in enumerate(traces):
            assert seen.setdefault(key,word[i])==word[i]
        h=len(set(t for row in traces for t in row))
        assert len(seen)<=h**3 and len(seen)>=3
        stats[U,len(seen)]+=1
        if len(seen)==m:
            separating[U]+=1
assert sum(stats.values())==4*(3**8-3*2**8+3)
for U in sorted(separating.keys()|{(0,), (0,1), (0,4), (0,1,3)}):
    print("247 patch, distinct words by count of local records",U,
          [(i,stats[U,i]) for i in range(3,m+1) if stats[U,i]])
