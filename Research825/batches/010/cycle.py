"""ID 054. Exact GF(7) masking and union bound checks, standard library only."""
from collections import Counter
from itertools import product, combinations
from math import comb

prefix = [(2, 0, 2), (6, 6, 2), (2, 5, 1), (4, 2, 5), (0, 3, 6), (4, 4, 3)]
seeds = list(product(range(7), repeat=3))


def scale(x):
    inv = pow(next(a for a in x if a), -1, 7)
    return tuple(a * inv % 7 for a in x)


def dot(a, b):
    return sum(i * j for i, j in zip(a, b)) % 7


def separated(x, y):
    return any((i - j) % 7 in (2, 3, 4, 5) for i, j in zip(x, y))


def check():
    columns = prefix + sorted(set(map(scale, seeds[1:])) - set(map(scale, prefix)))
    assert len(columns) == 57
    masks = [tuple(dot(c, seed) for c in columns) for seed in seeds]
    assert all(separated(mask[:6], masks[0][:6]) for mask in masks[1:])
    for i, j in combinations(range(57), 2):
        pairs = Counter((row[i], row[j]) for row in masks)
        assert len(pairs) == 49 and set(pairs.values()) == {7}
    print('054 mask length 57, 342 nonzero prefix checks, 1596 pair projections uniform')
    A = [(x, 2*x % 7) for x in range(7)]
    assert all(separated(x, y) for x, y in combinations(A, 2))
    C = [m[:6] + tuple((i+j) % 7 for i,j in zip(m[6:], a)) for m in masks for a in A]
    assert len(C) == 2401
    assert all(separated(x, y) for x, y in combinations(C, 2))
    for i, j in combinations(range(8), 2):
        pairs = Counter((row[i], row[j]) for row in C)
        assert len(pairs) == 49 and set(pairs.values()) == {49}
    print('054 masked C7^8 example, 2401 words, 2881200 separated pairs')
    for n, t in [(128, 2), (1024, 8), (4096, 64), (100000, 1000)]:
        B = sum(comb(2*n, i)*6**i for i in range(1, t+1))
        d = 1
        while 7**d < 4*B:
            d += 1
        r = 3*d
        assert r <= n
        assert B*7**r + (7**d-1)*3**r*7**d < 7**(r+d)
        print(f'054 union bound < 1 for n={n}, t={t}, d={d}, prefix={r}')


if __name__ == '__main__':
    check()
