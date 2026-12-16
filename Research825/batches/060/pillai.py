"""Exact check of the coefficient envelope and cutoff reduction, local ID 350."""
from bisect import bisect_left
from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt

LIMIT = 100000
Q = (6, 10, 20)


@lru_cache(None)
def rad(z):
    assert z > 0
    d, r = 2, 1
    while d*d <= z:
        if z % d == 0:
            r *= d
            while z % d == 0:
                z //= d
        d += 1
    return r * z


def powers(a):
    table = defaultdict(list)
    for x in range(2, 1 + isqrt(LIMIT // a)):
        h, n = a*x*x, 2
        while h <= LIMIT:
            table[h].append((x, n))
            h, n = h*x, n+1
    return table


def envelope(a, b, c, q):
    r = rad(a*b)
    s = rad(c) // gcd(rad(c), r)
    return c**q * r**(q+1) * s


def square_layer(a, b, c):
    z = 1
    for p in range(2, 1 + isqrt(c)):
        if c % (p*p) == 0 and c % (p**3) and (a*b) % p and all(p % i for i in range(2, 1+isqrt(p))):
            z *= p
    return z


def main():
    tabs = {a: powers(a) for a in range(1, 7)}
    improved = checks = count = nontrivial = exceptions = square = 0
    example = ()
    for a, ta in tabs.items():
        for b, tb in tabs.items():
            for c in range(1, 101):
                for q in Q:
                    best = max(g**q * rad(a*b*(c//g))**(q+1)
                               for g in range(1, c+1) if c % g == 0)
                    assert best == envelope(a, b, c, q)
                    checks += 1
            keys = sorted(tb)
            for h, xs in ta.items():
                for B in keys[bisect_left(keys, h-100):bisect_left(keys, h)]:
                    c = h-B
                    assert 1 <= c <= 100
                    g = gcd(B, c)
                    u, v, w = B//g, c//g, h//g
                    assert u+v == w and gcd(u, v) == 1
                    R = rad(u)*rad(v)*rad(w)
                    for x, n in xs:
                        for y, m in tb[B]:
                            if (m, n) == (2, 2):
                                square += 1
                                continue
                            count += 1
                            nontrivial += g > 1
                            z = square_layer(a, b, c)
                            improved += z > 1
                            exceptions += w > R
                            example = max(example, (h, a, b, c, x, y, m, n))
                            D = a*a*b*b*min(a, b)
                            assert R <= rad(a*b*v)*x*y
                            assert (x*y)**6 * D <= h**5
                            for q in Q:
                                # Use the exact score of THIS triple, never a global bound.
                                lhs = h**(q-5)*D**(q+1)*R**(6*(q+1))
                                rhs = (w**q * envelope(a, b, c, q))**6
                                assert lhs*z**6 <= rhs
    print("envelopes, included, g>1, w>R, excluded", checks, count,
          nontrivial, exceptions, square)
    print("strict envelope improvements", improved)
    print("largest (H,a,b,c,x,y,m,n)", example)


if __name__ == "__main__":
    main()
