"""ID 238. Exact characteristic-two multiplication matrices, no dependencies."""
from itertools import combinations as choose, combinations_with_replacement as multisets
from collections import Counter

V = range(7)
def reduce_row(basis, x):
    while x:
        j = x.bit_length()-1
        if not basis[j]:
            break
        x ^= basis[j]
    return x

def put(basis, x):
    y = reduce_row(basis, x)
    if y:
        basis[y.bit_length()-1] = y

def rows(d):
    indices = {u:i for i,u in enumerate(multisets(V,d))}
    basis = [0]*len(indices)
    for f in forms:
        for t in multisets(V,d-2):
            put(basis, sum(1<<indices[tuple(sorted(t+w))] for w in f))
    return basis,indices

forms = [[(i,i),((i+1)%7,(i+2)%7)] for i in V]
forms[-1].append((2,3))
def subspaces():
    # Three rows in reduced echelon form on eight columns.
    for pivots in choose(range(8),3):
        slots = [(i,j) for i,p in enumerate(pivots)
                 for j in range(p+1,8) if j not in pivots]
        for bits in range(1<<len(slots)):
            U = [1<<p for p in pivots]
            for k,(i,j) in enumerate(slots):
                if bits>>k & 1:
                    U[i] |= 1<<j
            yield U

if __name__ == '__main__':
    basis,_ = rows(8)
    assert len(basis) == 3003 and all(basis)
    basis,ind = rows(3)
    assert sum(map(bool,basis)) == 49
    pairs = list(choose(V,2))[:8]
    columns = [[1<<ind[tuple(sorted(pair+(i,)))] for i in V] for pair in pairs]
    products = [[0]*7]
    for v in range(1,256):
        j = v.bit_length()-1
        products.append([x^y for x,y in zip(columns[j],products[v^(1<<j)])])
    counts = Counter()
    for U in subspaces():
        b = basis.copy()
        for v in U:
            for x in products[v]:
                put(b,x)
        counts[sum(map(bool,b))-49] += 1
    shadow = {tuple(sorted((*p,j))) for p in pairs[:3] for j in V if j not in p}
    assert len(shadow) == 12
    assert min(counts) >= len(shadow) and sum(counts.values())==97155
    print('238 degree-eight rank, lex shadow, extra cubic ranks',3003,len(shadow),sorted(counts.items()))
