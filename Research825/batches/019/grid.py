"""ID 100. Exact finite audits of the grid argument. Run with python3 grid.py."""
from fractions import Fraction as F
from collections import defaultdict
from math import gcd, factorial

m = 10**7
assert sum(F(17**j, factorial(j)) for j in range(30)) > m
eps, r = F(16, 1000), F(106, 100)
assert F(144 * 17, m) < eps**2
assert 144 * F(99, 100)**2 > 120 * (F(1001, 1000) + eps / 3)
assert 2 * (r * (1 - eps) - 1) > r * (1 + eps) - 1
assert F(9, 10) * r < 1
assert r * (F(8, 10) + 4 * eps) < F(92, 100)
assert 2 * 18**3 * F(3, 5)**30 < F(1, 4)
print("rational bounds passed")
# Enumerate all primitive nonaxis directions producing at least two points.
# Count the entire line by cross-product intercept, weighting each site by 10*d/D'.
for n in range(1, 13):
    N = 4 * n
    sites = [(x, y, 2 if x//n == y//n or x//n + y//n == 3 else 3)
             for x in range(N) for y in range(N)]
    best = [0, 0]
    for dx in range(1, N):
        for dy in range(1-N, N):
            if not dy or gcd(dx, dy) != 1:
                continue
            counts = defaultdict(int)
            for x, y, w in sites:
                counts[dy*x - dx*y] += w
            i = int(dx != abs(dy))
            best[i] = max(best[i], max(counts.values()))
    assert best[0] == 8*n and best[1] <= 6*n
    print(n, *best)
