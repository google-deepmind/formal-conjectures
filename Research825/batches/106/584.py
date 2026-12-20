"""ID 584. Mutual avoidance by inclusion-exclusion in four dimensions."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
# Positions with coordinates between -6 and 6 have unique balanced base-13 codes.
steps = [s*13**i for i in range(4) for s in (-1,1)]
def halves(n, fixed=False):
    def extend(x, left):
        if not left:
            yield tuple(sorted(seen-{0}))
            return
        for d in steps:
            y = x+d
            if y not in seen:
                seen.add(y)
                yield from extend(y,left-1)
                seen.remove(y)
    seen = {0,1} if fixed else {0}
    yield from extend(1,n-1) if fixed else extend(0,n)

# OEIS A010575, offset 0.
c = [1,8,56,392,2696,18584,127160,871256,5946200,40613816,276750536,1886784200,12843449288]
for n in range(1,7):
    count = Counter()
    for path in halves(n,True):
        for k in range(n+1):
            count.update(combinations(path,k))
    assert 8*count[()] == c[n]
    terms = [0]*(n+1)
    for path in halves(n):
        for k in range(n+1):
            terms[k] += 8*sum(count.get(t,0) for t in combinations(path,k))
    total = sum((-1)**k*v for k,v in enumerate(terms))
    assert total == c[2*n]
    print(584,n,'avoidance',Fraction(total,c[n]**2),'moments',terms)
    del count

# Check the three odd lengths above 6 separately before the reference change.
for n in (3,4,5):
    count=Counter()
    for path in halves(n,True):
        for k in range(n+1): count.update(combinations(path,k))
    total=0
    for path in halves(n+1):
        for k in range(n+1):
            total+=8*(-1)**k*sum(count.get(t,0) for t in combinations(path,k))
    assert total==c[2*n+1]
    print(584,'odd',2*n+1,total)
