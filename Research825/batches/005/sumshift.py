"""Exact checks for local 030. Python 3, no dependencies."""
from collections import Counter
from math import factorial
from fractions import Fraction


def bipartite(N):
    neighbours = [set() for _ in range(N + 1)]
    for x in range(3, N // 3 + 1):
        for y in range(3, min(x, N // x) + 1):
            a, b = x + y, x * y
            assert 1 <= a < b <= N
            neighbours[a].add(b)
            neighbours[b].add(a)
    label = {}
    for vertex in range(1, N + 1):
        if vertex in label:
            continue
        label[vertex] = 0
        stack = [vertex]
        while stack:
            a = stack.pop()
            for b in neighbours[a]:
                if b not in label:
                    label[b] = 1 - label[a]
                    stack.append(b)
                elif label[b] == label[a]:
                    return False
    return True


assert bipartite(53) and not bipartite(54)
print("Green 22 least two-colour threshold", 54)
m = 3
K = m * m + m
U = factorial(K) ** m
law = Counter({1: 1})
for d in range(2, K + 1):
    nxt = Counter()
    for u, weight in law.items():
        for exponent in range(m):
            nxt[u * d**exponent] += weight
    law = nxt
assert sum(law.values()) == m ** (K - 1)
assert all(U % u == 0 for u in law)
signed = Counter({sgn*u: w for u, w in law.items() for sgn in (1, -1)})
for d in range(-K, K+1):
    if not d:
        continue
    shifted = Counter({d*u: w for u, w in signed.items()})
    assert sum((shifted - signed).values()) * m <= sum(signed.values())
print("Divisor support", len(law), "signed gap tests", 2*K)

# Cyclic model only. Aggregate the exact law before evaluating the shifts.
X, q, r = 37, 2, 4
res = Counter()
for u, w in law.items():
    res[u % X] += w
S = range(1, m + 1)
def f(s, n):
    return ((n % X) ** 2 + s * (n % X) + s**2) % 13 % r


A = B = M = D = 0
for u, weight in res.items():
    for n in range(X):
        gamma = (3*n*n + u*n + 5*u) % 7 % r
        a = Counter(f(s, n + q*s*s*u) for s in S)
        b = Counter(f(s, n + q*(j-k)*u) for s in S for j in S for k in S)
        A += weight * a[gamma]
        B += weight * b[gamma]
        M += weight * sum(f(s, n) == gamma for s in S)
        D += weight * sum((m*m*a[i]-b[i])**2 for i in range(r))
den = X * sum(res.values())
a, b, mu, d2 = [Fraction(x, den * m**p) for x, p in ((A,1),(B,3),(M,1),(D,6))]
assert b >= mu**2/r and (a - b)**2 <= d2 <= Fraction(24, m)
print("Cyclic model A, B, unshifted agreement, squared distance", a, b, mu, d2)
