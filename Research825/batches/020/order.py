"""ID 105. Test the quintic construction and count all occupied planes via triples."""
from collections import Counter
from itertools import combinations, product


def quintic(p):
    # T^5 - sum(c_i*T^i) must have no monic linear or quadratic divisor.
    for c in product(range(p), repeat=5):
        if not c[0]:
            continue
        def divides(div):
            f = [-x for x in c] + [1]
            for j in range(5, len(div)-2, -1):
                lead = f[j]
                for i, x in enumerate(reversed(div)):
                    f[j-i] = (f[j-i] - x*lead) % p
            return not any(f)
        if not any(divides((*t, 1)) for n in (1, 2) for t in product(range(p), repeat=n)):
            return c


def pair(x, c, p):
    f = [0]*10
    for i, a in enumerate(x):
        for j, b in enumerate(x):
            f[i+j] += a*b
    for k in range(8, 4, -1):
        for i, a in enumerate(c):
            f[k-5+i] += a*f[k]
    return (f[4] % p, (f[3]+c[4]*f[4]) % p)


def span(triple, p):
    rows = [list(x) for x in triple]
    i = 0
    for j in range(5):
        r = next((r for r in range(i, 3) if rows[r][j]), None)
        if r is None:
            continue
        rows[i], rows[r] = rows[r], rows[i]
        inv = pow(rows[i][j], -1, p)
        rows[i] = [x*inv % p for x in rows[i]]
        for k in range(3):
            if k != i:
                a = rows[k][j]
                rows[k] = [(x-a*y) % p for x,y in zip(rows[k], rows[i])]
        i += 1
        if i == 3:
            return tuple(map(tuple,rows))
    raise AssertionError("collinear triple")


for p in (3, 5, 7, 11):
    c = quintic(p)
    points = [(*v,1) for v in product(range(p),repeat=4) if pair((*v,1),c,p)==(0,0)]
    assert len(points) == p*(p-1)
    counts = Counter(span(t,p) for t in combinations(points,3))
    assert set(counts.values()) <= {1,4}
    print(p, c, len(points), Counter(counts.values())[1], Counter(counts.values())[4])
