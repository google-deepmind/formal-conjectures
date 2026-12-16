"""ID 236. All families of nonempty supports on four labels."""
from collections import Counter
from itertools import product

K=4
full=(1<<K)-1
count=(1<<full)
intersection=[full]*count
for mask in range(1,count):
    low=mask & -mask
    intersection[mask]=intersection[mask-low] & low.bit_length()

for r in (2,3,4):
    partitions=set()
    for coloring in product(range(r),repeat=K):
        blocks={sum(1<<j for j,c in enumerate(coloring) if c==a) for a in range(r)}
        blocks.discard(0)
        if len(blocks)>1:
            partitions.add(tuple(sorted(blocks)))
    queries=[tuple(sum(1<<(s-1) for s in range(1,full+1) if s&block)
                   for block in partition) for partition in partitions]
    depth=[0]*count
    bad=[False]*count
    for m in range(1,count):
        if intersection[m]:
            continue
        d=100
        for query in queries:
            children=[m&b for b in query]
            if m not in children:
                d=min(d,1+max(depth[c] for c in children))
        depth[m]=d
        # Does m contain an inclusion-minimal empty intersection of size > r?
        sub=[m^(1<<i) for i in range(full) if m&(1<<i)]
        bad[m]=any(bad[c] for c in sub) or (
            len(sub)>r and all(intersection[c] for c in sub))
        assert (d==100)==bad[m]
    print('236 arity, partitions, minimum adaptive depths (100 impossible)',
          r,len(partitions),sorted(Counter(depth[1:]).items()))
