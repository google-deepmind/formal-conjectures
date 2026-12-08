"""Exact certificate for the minimal five-block square-product classification.

Svyable research, 2026-12-08. AI-assisted computation (ChatGPT).
Python 3 standard library only; no floating point or external dependencies.
"""
from itertools import combinations
from math import gcd, isqrt, prod, comb

N, L = 52, 5

def block(a):
    return prod(range(a, a + L))

def kernel(n):
    """Return the squarefree part by trial division."""
    k, p = 1, 2
    while p * p <= n:
        parity = 0
        while n % p == 0:
            n //= p
            parity ^= 1
        if parity:
            k *= p
        p += 1
    return k * n

def xor_kernel(x, y):
    return x * y // gcd(x, y)**2

def main():
    starts = range(1, N - L + 2)
    expected = [(4, 13, 48, 1247500800), (5, 13, 48, 1871251200)]
    values = {a: block(a) for a in starts}
    direct, total = [], 0
    for a, b, c in combinations(starts, 3):
        if a + L > b or b + L > c:
            continue
        total += 1
        n = values[a] * values[b] * values[c]
        x = isqrt(n)
        if x*x == n:
            direct.append((a, b, c, x))
    assert total == comb(40, 3) == 9880
    assert direct == expected
    # Separate algorithm: parity of all prime exponents.
    kernels = {a: kernel(values[a]) for a in starts}
    parity = [(a, b, c) for a, b, c in combinations(starts, 3)
              if a + L <= b and b + L <= c
              and xor_kernel(kernels[a], kernels[b]) == kernels[c]]
    assert parity == [row[:3] for row in expected]
    # For disjoint blocks, any prime > 26 can occur at most once.
    eligible = [a for a in starts
                if all(values[a] % p for p in (29,31,37,41,43,47))]
    candidates = [(a,b,c) for a,b,c in combinations(eligible,3)
                  if xor_kernel(kernels[a],kernels[b]) == kernels[c]]
    assert candidates == [(2,20,21),(4,13,48),(5,13,48),(8,10,24)]
    print(f"Admissible triples: {total}")
    print(f"Square triples (starts and roots): {direct}")
    print(f"Parity candidates before disjointness: {candidates}")
    print("Eligible starts and kernels:", [(a,kernels[a]) for a in eligible])

if __name__ == "__main__":
    main()
