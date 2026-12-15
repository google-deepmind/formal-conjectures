"""ID 061. Exhaust small binary length functions and test full finite lifts."""
from itertools import combinations
from math import comb
from fractions import Fraction


def ball(n, r):
    return sum(comb(n, i) for i in range(r+1))


def syndromes(H, r):
    rows = [{0}] + [set() for _ in range(r)]
    for h in H:
        for i in range(r, 0, -1):
            rows[i].update(u ^ h for u in rows[i-1])
    return set.union(*rows)


def shortest(m, r):
    # A basis can be made systematic. Zero or duplicate columns never help.
    basis = tuple(1 << i for i in range(m))
    pool = sorted(set(range(1, 2**m)) - set(basis))
    for n in range(m, 2**m):
        if ball(n, r) < 2**m:
            continue
        for extra in combinations(pool, n-m):
            H = basis + extra
            if len(syndromes(H, r)) == 2**m:
                return H
    raise AssertionError


def mul(x, y):
    # GF(8) with irreducible polynomial X^3 + X + 1.
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x >= 8:
            x ^= 11
    return z


def lift(H, r, padding):
    assert len(H) + padding <= 8
    for a, h in enumerate(H + (0,)*padding):
        for v in range(8):
            z, u = h, v
            for _ in range(r):
                z, u = 8*z + u, mul(a, u)
            if z:
                yield z


if __name__ == '__main__':
    assert __debug__
    for r in (1, 2, 3):
        lengths = [len(shortest(m, r)) for m in range(1, 6)]
        assert all(x < y for x, y in zip(lengths, lengths[1:]))
        print('061 radius, lengths for m=1..5', r, lengths)
        for m, n in enumerate(lengths, 1):
            # Optimal redundancy at n-1 is m-1.
            ratio = Fraction(ball(n-1, r), 2**(m-1))
            assert ratio == 2*Fraction(ball(n, r), 2**m)*Fraction(ball(n-1, r), ball(n, r))
            H = shortest(m, r)
            if n+r <= 8:
                K = tuple(lift(H, r, r))
                assert len(K) == 8*(n+r)-r
                assert len(syndromes(K, r)) == 2**(m+3*r)
                print('061 lift radius, redundancy, length, syndromes',r,m+3*r,len(K),2**(m+3*r))
    H = shortest(3, 2)
    raw = tuple(lift(H, 2, 0))
    missing = sorted(set(range(512))-syndromes(raw,2))
    assert missing
    print('061 without padding, number missed, first missing',len(missing),missing[0])
