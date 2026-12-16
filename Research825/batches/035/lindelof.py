"""Finite stress test for the column-splitting step of 224. No forcing simulation."""
from itertools import product, combinations
from collections import Counter

n = 4
H = set(range(n))
hist = Counter()
for slots in product((1, 2), repeat=n*(n-1)):
    stream = iter(slots)
    columns = [[0 if x == y else next(stream) for y in range(n)] for x in range(n)]
    large = [{a for a in c if c.count(a) > 1} for c in columns]
    assert all(len(s) == 1 for s in large)
    exceptions = [{y for y in H if c[y] not in s} for c,s in zip(columns,large)]
    assert all(x in e and len(e) <= 2 for x,e in enumerate(exceptions))
    opt = next(k for k in range(1,n+1)
               if any(set.union(*family) == H for family in combinations(exceptions,k)))
    # Greedy analogue of extracting a subcover. It need not be optimal.
    left = H.copy()
    steps = 0
    while left:
        left -= exceptions[min(left)]
        steps += 1
    assert opt <= steps <= n
    hist[opt] += 1
assert sum(hist.values()) == 4096 and set(hist) == {2,3,4}
print("224 private-zero matrices by minimum exceptional cover size", sorted(hist.items()))
