"""ID 307. Python 3, exact arithmetic throughout."""
from math import gcd, isqrt

def test(k, r, m):
    # Kronecker encoding of length-r products. No digit carry is possible.
    w = (r * m * m).bit_length()
    radix = 1 << w
    def mul(x, y):
        z = x * y
        z = (z & ((1 << (r*w)) - 1)) + (z >> (r*w))
        return sum(((z >> (w*i)) & (radix-1)) % m << (w*i) for i in range(r))
    a, b, e = 1, radix + m-1, k
    while e:
        if e % 2:
            a = mul(a, b)
        e //= 2
        if e:
            b = mul(b, b)
    return a == (radix ** (k % r) + m - 1 if k % r else 0)

def harmonic(p, r):
    h = [0]*r
    for j in range(1, p):
        h[j % r] += pow(j, -1, p)
    return all(a % p == 0 for a in h)

def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))

bounded, filtered, passed = 0, [], []
for p in range(3, 100001, 2):
    if not prime(p):
        continue
    for r in range(2, isqrt(2*(p-1))+1):
        q, s = divmod(p-1, r)
        if s > q or r-s >= q:
            continue
        bounded += 1
        if pow(r, p-1, p*p) != 1:
            continue
        filtered.append((p, r))
        ok = harmonic(p, r)
        assert ok == test(p, r, p*p) == test(p*p, r, p*p)
        if ok:
            passed.append((p, r))
print("307 after root count, after norm test, passes", bounded, len(filtered), passed)
assert all(r < 5 for p, r in passed)

count = positives = 0
for p in range(2, 60):
    if not prime(p):
        continue
    for exponent in (2, 3):
        m = p**exponent
        for t in (1, 2, 3, 5, 7):
            n = t*m
            if t % p == 0:
                continue
            for r in range(2, 19):
                if gcd(n, r) != 1:
                    continue
                count += 1
                local = test(n, r, m)
                assert local == (test(n, r, p) and test(p, r, m))
                positives += local
print("307 local lifting checks, positives", count, positives)
