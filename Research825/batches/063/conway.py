"""Necessary two-fiber tests for Conway's 99-graph, standard Python only."""
from itertools import permutations
from math import comb, factorial
from functools import lru_cache


def profile(n, shared):
    """Count permutations by fixed points avoiding flips of shared pairs."""
    mate = {i: i ^ 1 for i in range(2 * shared)}

    @lru_cache(None)
    def extend(mask):
        i = mask.bit_count()
        if i == n:
            return (1,)
        out = [0] * (n - i + 1)
        for j in range(n):
            if mask >> j & 1 or j == mate.get(i):
                continue
            for k, count in enumerate(extend(mask | (1 << j))):
                out[k + (i == j)] += count
        return tuple(out)

    ans = extend(0)
    assert sum(ans) == sum((-1)**k * comb(2 * shared, k) * factorial(n - k)
                           for k in range(2 * shared + 1))
    if n <= 8:
        direct = [0] * (n + 1)
        for p in permutations(range(n)):
            if all(p[i] != mate[i] for i in mate):
                direct[sum(i == j for i, j in enumerate(p))] += 1
        assert tuple(direct) == ans
    return ans


def pairs(xs):
    if not xs:
        yield ()
    for i in range(1, len(xs)):
        for tail in pairs(xs[1:i] + xs[i+1:]):
            yield ((xs[0], xs[i]),) + tail


for n in (2, 4, 6, 8):
    for k in range(n // 2 + 1):
        profile(n, k)

hist = [0] * 7
for edges in pairs(tuple(range(12))):
    hist[sum(a ^ 1 == b for a, b in edges)] += 1
assert sum(hist) == 10395 and hist[5] == 0
total = 0
for k, num in enumerate(hist):
    if not num:
        continue
    row = profile(12, k)
    print("369 shared", k, "matchings", num, "fixed-point histogram", *row)
    total += num * sum(row)
print("369 forbidden normalized choices", 10395 * factorial(12) - total,
      "out of", 10395 * factorial(12))

# Check common neighbors and quotient row sums for a single prism.
# One prism is K3 x K2. Coordinates are fiber and sign.
p = range(6)
adj = lambda i, j: i != j and (i // 2 == j // 2 or i % 2 == j % 2)
for i in p:
    assert sum(adj(i, j) for j in p) == 3
    assert sum(2 - (i == j) - adj(i, j) for j in p) == 8
    for j in p:
        if i != j:
            # A same-fiber edge already has a common root outside this prism.
            assert sum(adj(i, k) and adj(j, k) for k in p) + (i // 2 == j // 2) == 2 - adj(i, j)
