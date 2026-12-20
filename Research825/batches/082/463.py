"""ID 463. Exclude all nonzero integral cubics of total degree <= 3, height <= 6."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import product
from math import ceil, factorial, floor

H, Q = 6, 10**60
N = 72
e0 = sum(F(1, factorial(k)) for k in range(N + 1))
e1 = e0 + F(1, N * factorial(N))  # geometric series bound


def atan_inv(q):
    # Alternating series, N even.
    lower = sum(F((-1)**k, (2*k + 1) * q**(2*k + 1)) for k in range(N))
    return lower, lower + F(1, (2*N + 1) * q**(2*N + 1))


# (5+i)^4 (239-i) has equal positive coordinates.
x, y = 1, 0
for _ in range(4):
    x, y = 5*x - y, x + 5*y
assert 239*x + y == 239*y - x > 0
a, b = atan_inv(5)
c, d = atan_inv(239)
p0, p1 = 16*a - 4*d, 16*b - 4*c  # Machin's identity
assert 2 < e0 < e1 < 3 < p0 < p1 < 4
powers = [(n-j, j) for n in range(4) for j in range(n+1)]
L = [floor(Q * e0**i * p0**j) for i, j in powers]
U = [ceil(Q * e1**i * p1**j) for i, j in powers]
error = H * sum(u-l for l,u in zip(L,U))
assert 0 < error <= 10 * H * 2


def half(weights):
    for v in product(range(-H, H+1), repeat=5):
        yield sum(x*y for x,y in zip(weights,v)), v


right = sorted(s for s,_ in half(L[5:]))
assert len(right) == (2*H+1)**5 and right.count(0) == 1
best = None
for s, v in half(L[:5]):
    j = bisect_left(right, -s)
    # At zero the successor can be needed to skip the trivial pair.
    for k in (j-1, j, j+1):
        if 0 <= k < len(right):
            t = right[k]
            if t == 0 and not any(v):
                continue
            if best is None or abs(s+t) < best:
                best, left, target = abs(s+t), v, t

assert best - error > 31 * 10**50
w = left + next(v for t, v in half(L[5:]) if t == target)
assert any(w) and abs(sum(x*y for x,y in zip(w,L))) == best
print("463 nonzero vectors", (2*H+1)**10 - 1, "powers", powers)
print("scaled minimum", best, "error <=", error, "scale", Q)
print("witness for scaled minimum", w)
