"""Exact finite checks for local 055. Run with Python 3.10+."""
from itertools import combinations
from math import comb, isqrt
from collections import Counter
from fractions import Fraction


def compare(p, k, c):
    # For p prime, dilation + translation preserves both optima.
    # Enumerate samples containing 0 and 1, then weight by full orbit size.
    assert 2 <= k < p and 1 <= c <= p
    seen = set()
    outcomes = Counter()
    for rest in combinations(range(2, p), k-2):
        A = (0, 1, *rest)
        if A in seen:
            continue
        orbit = {tuple(sorted((u*a+b) % p for a in A))
                 for u in range(1, p) for b in range(p)}
        seen.update(B for B in orbit if B[:2] == (0, 1))
        rows = [sum(1 << ((a+t) % p) for a in A) for t in range(p)]

        def coverage(T):
            mask = 0
            for t in T:
                mask |= rows[t]
            return mask.bit_count()

        # Normalize the intercept to zero. A constant map is allowed.
        affine = max(coverage([*((u*a) % p for a in A), t])
                     for u in range(p) for t in range(p))
        if c == k+1 and affine == p:
            best = p
        else:
            best = 0
            for extra in combinations(range(1, p), c-1):
                best = max(best, coverage((0, *extra)))
                if best == p:
                    break
        if c == k+1:
            assert affine <= best
        outcomes[best, affine] += len(orbit)
    assert sum(outcomes.values()) == comb(p, k)
    return (Fraction(sum(n for (b, a), n in outcomes.items() if b == p), comb(p, k)),
            Fraction(sum(n for (b, a), n in outcomes.items() if a == p), comb(p, k)))


if __name__ == '__main__':
    for p, k, c, f in [(7, 4, 2, Fraction(3, 5)), (11, 3, 4, Fraction(1, 3)),
                       (11, 4, 3, Fraction(1, 6))]:
        assert compare(p, k, c)[0] == f
    print("055: three pinned rational regression checks passed")
    print("p k c unrestricted affine-plus-one")
    for p in (5, 7, 11, 13, 17, 19, 23):
        k = isqrt(p)
        print(p, k, k+1, *compare(p, k, k+1), flush=True)
    # exp(98) > 2^141 by a strict rational Taylor lower bound.
    from math import factorial
    assert sum(Fraction(98**i, factorial(i)) for i in range(151)) > 2**141
    assert 3 * (1+6) < 100 and (198+2)*99 == 198*100
    print("055: finite range constants checked")
