"""ID 108. Exact tests of central-band compression. Python 3, no imports beyond stdlib."""
from itertools import combinations, product
from collections import Counter
from math import comb


def lines(points):
    for p, q in combinations(points, 2):
        x, y = p
        det = {r: (q[0]-x)*(r[1]-y)-(q[1]-y)*(r[0]-x) for r in points}
        block = tuple(r for r in points if det[r] == 0)
        if block[:2] == (p, q):
            left = sum(t > 0 for t in det.values())
            right = sum(t < 0 for t in det.values())
            yield block, (left, right)


def check(points, c):
    points = tuple(sorted(points))
    n = len(points)
    band = {i for i in range(1, n+1) if abs(2*i-n-1) <= c}
    lo, hi = min(band), max(band)
    table = dict(lines(points))
    marked = [b for b, (x, y) in table.items() if x < hi and n-y >= lo]
    degree = Counter(p for b in marked for p in b)
    below, above = set(points[:lo-1]), set(points[hi:])
    assert all(degree[p] for p in below | above)
    pairs = []
    for b in marked:
        unique = [p for p in b if degree[p] == 1]
        pairs.extend(zip([p for p in unique if p in below],
                         [p for p in unique if p in above]))
    if n - 2*len(pairs) < 2:
        pairs.pop()
    removed = {p for pair in pairs for p in pair}
    core = [p for p in points if p not in removed]
    assert 2 <= len(core) <= 3*comb(len(marked), 2) + 2*len(band) + 2
    new = dict(lines(core))
    for b, (x, y) in table.items():
        rem = tuple(p for p in b if p not in removed)
        if len(rem) >= 2:
            u, v = new[rem]
            if b in marked:
                assert abs(u-v) == abs(x-y)
            else:
                assert abs(u-v) > c
    before, after = [min(abs(u-v) for u, v in t.values()) for t in (table, new)]
    assert after >= min(before, c+1)
    return n, len(core), before, after


if __name__ == '__main__':
    tests = [check(s, c) for n in range(2, 10)
             for s in combinations(product(range(3), repeat=2), n)
             for c in range(1, min(n, 4))]
    print('tests, strict reductions:', len(tests), sum(x > y for x,y,_,_ in tests))
    for extra in [[], [(0,1)], [(0,1), (3,2)]]:
        print('n, core, old min, new min:', check([(i,0) for i in range(-20,21)] + extra, 1))
