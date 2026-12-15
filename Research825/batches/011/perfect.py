"""059. Syndrome uniqueness and Steiner packing stability. Python >= 3.10."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from functools import reduce
from operator import xor


def audit(cols, m, r):
    n = len(cols)
    def syn(A):
        return reduce(xor, (cols[i] for i in A), 0)
    def parts(t):
        return combinations(range(n), t)

    mu = Counter(syn(A) for t in range(r+1) for A in parts(t))
    if len(mu) != 1 << m:
        return None
    E = sum(mu.values()) - (1 << m)
    bad = {A for A in parts(r) if mu[syn(A)] > 1}
    dirty = {T for T in parts(r+1) if any(A in bad for A in combinations(T, r))}
    W = comb(2*r+1, r+1)
    assert len(bad) <= 2*E
    assert len(dirty) <= len(bad)*(n-r)
    clean = set()
    mixed = 0
    witnesses = set()
    for U in parts(2*r+1):
        if syn(U):
            continue
        j = sum(A in bad for A in combinations(U, r))
        if not j:
            for T in combinations(U, r+1):
                assert T not in clean and T not in dirty
                clean.add(T)
        elif j < W:
            mixed += 1
            T = next(T for T in combinations(U, r+1)
                     if T in dirty and tuple(i for i in U if i not in T) not in bad)
            assert T not in witnesses
            witnesses.add(T)
    missed = comb(n, r+1)-len(clean)
    assert mixed <= len(dirty)
    assert missed <= len(dirty)+(W-1)*mixed <= 2*W*(n-r)*E
    assert missed*(r+1) >= comb(n,r)*((n-r)%(r+1))
    return E, len(bad), len(dirty), mixed, len(clean)//W, missed


def golay():
    g = sum(1 << i for i in (11, 9, 7, 6, 5, 1, 0))
    x = 1
    for _ in range(23):
        yield x
        x <<= 1
        if x >= 2048:
            x ^= g
    assert x == 1


if __name__ == '__main__':
    assert __debug__
    for r in (1, 2, 3):
        data = Counter()
        for cols in combinations_with_replacement(range(8), 8):
            out = audit(cols, 3, r)
            if out is not None:
                data[out] += 1
        print('059 r, covers among all 6435 column multisets, mixed cases',
              r, sum(data.values()), sum(v for a,v in data.items() if a[3]))
    H = tuple(range(1,16))
    G = tuple(golay())
    assert audit(H,4,1) == (0,0,0,0,35,0)
    assert audit(G,11,3) == (0,0,0,0,253,0)
    print('059 Hamming and Golay clean blocks',35,253)
    for extra in (0,G[0]):
        print('059 Golay extension',extra,'(excess,bad,dirty,mixed,clean,missed)',
              audit(G+(extra,),11,3))
