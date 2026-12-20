"""Finite cyclic lamps. Distances by BFS, subgroups by exact binary elimination."""
from collections import Counter, deque
from itertools import accumulate

def test(m):
    # Right actions of the toggle, shift, and inverse shift.
    zero = (0, 0)
    d = {zero: 0}
    q = deque([zero])
    while q:
        mask, j = u = q.popleft()
        for v in [(mask ^ (1 << j), j), (mask, (j+1)%m), (mask, (j-1)%m)]:
            if v not in d:
                d[v] = d[u]+1
                q.append(v)
    assert len(d) == m*(1<<m)
    hist = Counter(d.values())
    balls = list(accumulate(hist[j] for j in range(max(hist)+1)))
    def rot(x, i):
        i %= m
        return ((x<<i)|(x>>(m-i))) & ((1<<m)-1)
    def insert(pivots, x):
        while x:
            t = x.bit_length()
            if t not in pivots:
                pivots[t] = x
                return True
            x ^= pivots[t]
        return False

    maxdepth = tested = 0
    for a in range(1,1<<m):
        L = d[a,0]
        pivots = {}
        insert(pivots,a)
        words = [0]
        for j in range(1, m+1):
            fresh = [x for x in (rot(a,j),rot(a,-j)) if insert(pivots,x)]
            if not fresh:
                break
            x = fresh[0]
            assert d[x,0] <= L + 2*j
            if a == 1: # one witness per strict step
                words += [y^x for y in words]
                assert len(set(words)) == 1<<j
                assert max(d[y,0] for y in words) <= j*L+j*(j+1)
        k = j-1
        assert all(not insert(pivots,rot(a,i)) for i in range(m))
        if a == 1:
            assert k == m//2
        maxdepth = max(maxdepth,k)
        for r in range(L, max(L,k)+1):
            assert 2**min(k,r) <= balls[min(3*r*r,len(balls)-1)]
            tested += 1
    assert maxdepth == m//2
    print("436 lamps, states, nonzero seeds, maximum depth, tested scales",m,len(d),2**m-1,maxdepth,tested)
for m in range(1,14):
    test(m)
