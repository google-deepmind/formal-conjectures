"""ID 221. Exhaust all linear two-by-two presentations over a six-dimensional ring."""
from itertools import product
from collections import Counter

# Basis 1, x, y, z, xy, xz. Every other quadratic monomial vanishes.
B = (1, 2, 4, 8, 16, 32)
def multiply(a,b):
    v = (a if b&1 else 0) ^ ((b & ~1) if a&1 else 0)
    if a&2:
        v ^= (b & 12) << 2
    if b&2:
        v ^= (a & 12) << 2
    return v

table = [[multiply(a,b) for b in range(64)] for a in range(64)]
assert all(table[a][table[b][c]] == table[table[a][b]][c]
           for a,b,c in product(B,repeat=3))
assert all(table[a][b] == table[b][a] for a,b in product(range(64),repeat=2))
assert [a for a in range(64) if all(not table[a][b] for b in B[1:4])] == [0,16,32,48]

def scale(c,v):
    return table[c][v&63] | (table[c][v>>6] << 6)

def eliminate(cols):
    pivots = {}
    kernel = []
    for i, v in enumerate(cols):
        w = 1 << i
        while v and v.bit_length() in pivots:
            x,y = pivots[v.bit_length()]
            v ^= x
            w ^= y
        if v:
            pivots[v.bit_length()] = v,w
        else:
            kernel.append(w)
    return pivots,kernel

def rank(cols):
    return len(eliminate(cols)[0])

def ext1(d,kernel,pivots,width):
    # N is the quotient of F_2^width by the span of pivots.
    def reduceN(v):
        for i in sorted(pivots,reverse=True):
            if (v>>(i-1))&1:
                v ^= pivots[i][0]
        return v
    basis = [1<<i for i in range(width) if i+1 not in pivots]
    def image(a,b):
        return sum(reduceN(scale(v&63,a)^scale(v>>6,b)) << (width*j)
                   for j,v in enumerate(kernel))
    cob = []
    coc = []
    for i,u in product(range(2),basis):
        a,b = (u,0) if i==0 else (0,u)
        w = sum(reduceN(scale(v >> (6*i) & 63,u)) << (width*j)
                for j,v in enumerate(d))
        assert not image(w & ((1<<width)-1),w >> width)
        cob.append(w)
        coc.append(image(a,b))
    return len(coc)-rank(coc)-rank(cob)

counts = Counter()
for a,b,c,d in product(range(0,16,2),repeat=4):
    cols = (a | b<<6,c | d<<6)
    im,ker = eliminate(scale(t,v) for v in cols for t in B)
    assert len(im)+len(ker)==12
    h = ext1(cols,ker,{},6)
    g = ext1(cols,ker,im,12)
    assert min(h,g) >= 0
    counts[bool(h),bool(g)] += 1
    def full(v):
        return {v&63,v>>6} in ({4,8}, {4,12}, {8,12})
    expected = cols==(0,0) or (full(cols[0] or cols[1]) and (not cols[0] or not cols[1] or cols[0]==cols[1]))
    assert (h==g==0) == expected
print('221 presentations by (Ext1 to ring nonzero, Ext1 to module nonzero)', sorted(counts.items()))
