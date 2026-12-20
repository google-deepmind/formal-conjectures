"""Finite exclusion certificate for exp(1) + pi. CPython 3, no dependencies."""
from fractions import Fraction as F
from math import factorial


def atan_bounds(d, n):
    assert d > 1 and n % 2 == 0
    lo = sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n))
    return lo, lo + F(1, (2*n+1)*d**(2*n+1))


def bounds():
    # Retain through 260! and dominate the omitted terms by a geometric series.
    e = sum(F(1, factorial(k)) for k in range(261))
    a, b = atan_bounds(5, 340)
    x, y = atan_bounds(239, 100)
    return e + 16*a - 4*y, e + F(1, 260*factorial(260)) + 16*b - 4*x


def neighbors(lo, hi, limit):
    assert 5 < lo < hi < 6
    a, b, c, d = 5, 1, 6, 1
    while b+d <= limit:
        p, q = a+c, b+d
        if p*lo.denominator < q*lo.numerator:
            a, b = p, q
        elif p*hi.denominator > q*hi.numerator:
            c, d = p, q
        else:
            raise ArithmeticError("Enclosure too wide")
    assert b*c-a*d == 1 and max(b,d) <= limit < b+d
    assert F(a,b) < lo < hi < F(c,d)
    return a, b, c, d


if __name__ == "__main__":
    lo, hi = bounds()
    assert hi-lo < F(1, 10**470)
    for k in [6, 200]:
        a, b, c, d = neighbors(lo, hi, 10**k)
        print("464", k, a, b, c, d)
