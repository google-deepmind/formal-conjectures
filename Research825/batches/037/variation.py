"""232. Check the coarea accounting including endpoints on discrete samples."""
from itertools import product
from collections import Counter
levels = range(-2,3)
hist = Counter()
for line in product(levels,repeat=7):
    edges = list(zip(line,line[1:]))
    tv = sum(abs(a-b) for a,b in edges)
    crossings = [sum(min(a,b)<=s<max(a,b) for a,b in edges) for s in range(-2,2)]
    assert sum(crossings)==tv
    assert tv<=4*max(crossings)
    hist[tv]+=1
assert hist[24]==2
print('232 lines, max variation, maximizers',sum(hist.values()),max(hist),hist[24])
