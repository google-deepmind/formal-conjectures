"""Reproduce the peripheral peeling tests using only the standard library."""
from itertools import permutations
from math import isqrt


def rooted_trees(limit):
    # A rooted tree is a sorted tuple of unordered rooted subtrees.
    trees = []
    def build(size, a):
        if not size:
            yield ()
        for i in range(a, len(trees)):
            n, t = trees[i]
            if n > size:
                break
            for b in build(size-n, i):
                yield (t,) + b
    for n in range(1, limit+1):
        layer = list(build(n-1, 0))
        trees.extend((n, t) for t in layer)
        yield from layer


def index(t):
    parent = []
    def add(tree, p):
        v = len(parent)
        parent.append(p)
        for child in tree:
            add(child, v)
    add(t, -1)
    n = len(parent)
    D = [[0]*n for _ in parent]
    for v in range(1, n):
        for u in range(v):
            D[u][v] = D[v][u] = D[u][parent[v]] + 1
    return parent, D


def test(limit):
    failed = covered = 0
    first = None
    for t in rooted_trees(limit):
        parent, D = index(t)
        n = len(D)
        k = 1 + isqrt(n-1)
        order = sorted(range(n), key=lambda v: -D[0][v])
        balls = [[sum(1 << x for x in range(n) if D[v][x] <= 2*r)
                  for v in range(n)] for r in range(k)]
        def peel(radii):
            S = (1 << n)-1
            for r in radii:
                if not S:
                    return True
                v = next(x for x in order if S >> x & 1)
                S &= ~balls[r][v]
            return not S
        descending = tuple(reversed(range(k)))
        if not peel(descending):
            failed += 1
            solution = next((p for p in permutations(descending) if peel(p)), None)
            assert solution is not None
            if first is None:
                first = parent, solution
        covered += 1
    print('223 rooted trees, descending failures, first parents and successful order',
          covered, failed, first)
    return covered, failed, first


if __name__ == '__main__':
    assert test(13) == (20299, 17, ([-1, 0, 0, 0, 3, 0, 5, 6, 7], (2, 0, 1)))
