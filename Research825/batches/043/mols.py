"""ID 269. Exact quotient defects for common transversals, Python 3."""
from collections import Counter
from math import comb
from itertools import combinations


def slopes(q):
    assert q in (2, 3, 4, 5)
    def value(x, y, t):
        if q != 4:
            return (t*x + y) % q
        # F4 = F2[z]/(z²+z+1).
        product = (x if t & 1 else 0) ^ (x << 1 if t & 2 else 0)
        return y ^ product ^ (7 if product & 4 else 0)
    return [[value(i, j, s) for i in range(q) for j in range(q)]
            for s in range(1, q)]


def check(family, n):
    for square in family:
        assert set(square) == set(range(n))
        for i in range(n):
            assert len(set(square[n*i:n*i+n])) == len(set(square[i::n])) == n
    for A, B in combinations(family, 2):
        assert len(set(zip(A, B))) == n*n


def vectors(capacity, k):
    if len(capacity) == 1:
        if k <= capacity[0]:
            yield (k,)
        return
    for x in range(min(k, capacity[0])+1):
        for rest in vectors(capacity[1:], k-x):
            yield (x,) + rest


def tables(col, a, remaining):
    if remaining == 1:
        yield col
        return
    for row in vectors(col, a):
        for tail in tables(tuple(c-x for c, x in zip(col, row)), a, remaining-1):
            yield row + tail


def histogram(b, a):
    family = slopes(b)
    check(family, b)
    counts = Counter()
    for X in tables((a,)*b, a, b):
        deviations = []
        for L in family:
            d = [-a]*b
            for s, m in zip(L, X):
                d[s] += m
            deviations.extend(d)
        energy = sum(x*x for x in deviations)
        assert energy == b*sum(x*x for x in X) - b*a*a
        assert energy >= b*(a % b)*(b - a % b)
        cost = sum(x for x in deviations if x > 0)
        assert energy <= 2*cost*cost
        r = a % b
        assert cost >= r*(b-r)
        assert all(b*m == a + sum(deviations[k*b+L[i]]
                   for k, L in enumerate(family)) for i, m in enumerate(X))
        counts[cost] += 1
    best = min(counts)
    assert best == r*(b-r)
    assert counts[best] == ((b-1)*comb(b, r) if r else 1)
    print("b, a, tables, min cost, minimizers", b, a, sum(counts.values()), best, counts[best])


def main():
    # Build and verify two MOLS(12) projecting onto the two MOLS(3).
    P, Q = slopes(3), slopes(4)
    check(Q, 4)
    products = [[4*A[3*(x//4)+(y//4)] + B[4*(x % 4)+(y % 4)]
                 for x in range(12) for y in range(12)] for A, B in zip(P, Q)]
    check(products, 12)
    for L, A in zip(products, P):
        assert all(L[i]//4 == A[3*((i//12)//4)+(i % 12)//4] for i in range(144))
    print("verified two orthogonal product squares of order 12")
    for b, a in [(3, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 2), (5, 3)]:
        histogram(b, a)


if __name__ == "__main__":
    main()
