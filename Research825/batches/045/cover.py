"""ID 279. Exact covering test in all fibers of the XOR map on three blocks."""
from itertools import combinations, product
from collections import Counter

m, d, Q = 3, 2, 64
N = m*m
assert d < m and Q > N*(1 << d)

def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >= Q:
            x ^= Q | 3  # X^6 + X + 1
        y >>= 1
    return z

for x in range(1, Q):
    assert len({mul(x, y) for y in range(Q)}) == Q

def trace(x):
    t = 0
    for _ in range(6):
        t ^= x
        x = mul(x, x)
    assert t in (0, 1)
    return t

def generate(u, v):
    for _ in range(N):
        yield trace(u)
        u = mul(u, v)

def repair(bits, x, b):
    row = list(bits)
    for j in range(m):
        row[m*b+j] ^= (sum(row[j::m]) & 1) ^ (x >> j & 1)
    assert all((sum(row[j::m]) & 1) == (x >> j & 1) for j in range(m))
    return tuple(row)

base = [tuple(generate(u, v)) for u, v in product(range(Q), repeat=2)]
counts = []
for x in range(1 << m):
    rows = {repair(bits, x, b) for b in range(m) for bits in base}
    sizes = Counter()
    for I in combinations(range(N), d):
        sizes[len({tuple(r[i] for i in I) for r in rows})] += 1
    assert sizes == {4: 36}
    assert len({r[::m] for r in rows}) == 4  # obstruction at size m
    counts.append(len(rows))
print('279 rows in each fiber, total projections', counts, (1 << m)*36)

# Oracle answers for two attempts, each returning one of three valid T replies.
# A 1 means that this reply decodes to a valid source answer.
patterns = list(product((0, 1), repeat=3))
robust = 0
for a, b in product(patterns, repeat=2):
    forced = all(a[i] or b[j] for i, j in product(range(3), repeat=2))
    assert forced == (all(a) or all(b))
    robust += forced
assert robust == 15
print('279 robust two-attempt tables', robust, 'of 64')

# A proper subset of a larger fiber. Compute projections by transposing
# 65,536 rows to 36 arbitrary-precision bit masks.
m, Q, N = 6, 256, 36
assert Q > N*2**d
def byte_mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >= Q:
            x ^= 0x11b
        y >>= 1
    return z
table = [[byte_mul(x, y) for y in range(Q)] for x in range(Q)]
assert all(len(set(r)) == Q for r in table[1:])
# A fixed nonzero linear functional (lowest bit) replaces trace.
cols = [bytearray() for _ in range(N)]
distinct = set()
for u, v in product(range(Q), repeat=2):
    bits = []
    for _ in range(N-m):
        bits.append(u & 1)
        u = table[u][v]
    row = repair(bits+[0]*m, 37, m-1)
    distinct.add(row)
    for col, bit in zip(cols, row):
        col.append(bit)
masks = [int.from_bytes(c,'little') for c in cols]
weights = [min((a & b).bit_count(), (a & ~b).bit_count(), (b & ~a).bit_count(),
               Q*Q-(a | b).bit_count()) for a,b in combinations(masks,2)]
assert len(distinct) < 2**(N-m) and min(weights)>0 and len(weights)==630
print('279 larger fiber, distinct, size, projections, minimum pattern count with repeats',
      len(distinct), 2**(N-m), len(weights), min(weights))
