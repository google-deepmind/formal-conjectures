"""ID 462. Deterministic specializations with fresh ramification. Python 3."""
from itertools import permutations
from math import isqrt, prod


def det(matrix):
    # Leibniz determinant, only 5 by 5
    total = 0
    for p in permutations(range(5)):
        sign = (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        total += sign * prod(matrix[i][j] for i, j in enumerate(p))
    return total


def disc(a):
    # Columns consist of x^j f'(x) modulo f = x^5 + 5ax + 4a.
    # The norm is the discriminant since (-1)^(5 choose 2) = +1.
    cols = [[5*a, 0, 0, 0, 5]]
    for _ in range(4):
        b, c, d, e, f = cols[-1]
        cols.append([-4*a*f, b-5*a*f, c, d, e])
    return det(cols)  # invariant under transpose


def mul7(f, g):
    c = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            c[i+j] = (c[i+j]+x*y) % 7
    return c


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failure")


def quadratic_example(factors):
    # E=Q(sqrt(2)), t=5+sqrt(2), a=134+50sqrt(2)
    check(17**2 % 41 == 2 and 3**2 % 7 == 2)
    check(5*(5**2+2)-1 == 134 and 5*2*5 == 50)
    norm = 134**2-2*50**2
    check(norm == 41*316 and norm % (41**2) != 0)
    check((134+50*17) % 41 == 0)
    check(2000*(5-17)*(134-50*17) % 41 != 0)
    a = 134+50*3
    check(factors == [4*a % 7, 5*a % 7, 0, 0, 0, 1])
    check(2000*(5+3)*a % 7 != 0)
    print("quadratic base, norm", norm, "one-sided ramification prime", 41)


def main():
    cubic = [-2, -2, 2, 1]
    check(all(sum(c*x**i for i, c in enumerate(cubic)) % 7 for x in range(7)))
    factors = mul7(mul7([2, 1], [3, 1]), cubic)
    quadratic_example(factors)
    bad = 1
    for t in (6, 8, 13, 15, 20, 22, 27, 29):
        a = 5*t*t-1
        check(factors == [4*a % 7, 5*a % 7, 0, 0, 0, 1])
        D = disc(a)
        check(D == (2000*t*a*a)**2 and D % 7 != 0)
        q = next(q for q in range(3, a+1, 2)
                 if a % q == 0 and a % (q*q) and bad % q
                 and all(q % d for d in range(3, isqrt(q)+1, 2)))
        print("t", t, "a", a, "fresh prime", q, "sqrt_disc", isqrt(D))
        bad *= D


if __name__ == "__main__":
    main()
