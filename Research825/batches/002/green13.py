"""Finite consistency checks for rows 010 and 011. Python 3, no dependencies."""
from fractions import Fraction
from itertools import product

WORD = tuple(int(d) - 1 for d in "1333221232131211333233")


def check_density(n):
    """Check progression count normalizations and Fourier fourth moments exactly."""
    pairs = tuple(product(range(n), repeat=2))
    for mask in range(1 << n):
        A = {x for x in range(n) if (mask >> x) & 1}
        # DeepMind counts all pairs, including degenerate progressions.
        count = sum(x in A and (x+d) % n in A and (x+2*d) % n in A
                    and (x+3*d) % n in A for x, d in pairs)
        # Compare with an average of products of the four indicators.
        avg = sum(Fraction(sum(all((x+j*d) % n in A for j in range(4))
                               for x in range(n)), n) for d in range(n)) / n
        assert Fraction(count, n*n) == avg
        # The nonzero-frequency fourth moment is E(A)/n^3 - (|A|/n)^4
        # by orthogonality. Compute E(A) using both sums and differences.
        plus, minus = [0]*n, [0]*n
        for a,b in product(A, repeat=2):
            plus[(a+b) % n] += 1
            minus[(a-b) % n] += 1
        e = sum(t*t for t in plus)
        assert e == sum(t*t for t in minus)
        moment = Fraction(e, n**3) - Fraction(len(A), n)**4
        assert moment >= 0
        assert (moment == 0) == (len(A) in {0, n})
    return 1 << n


def symmetric(color, x, d):
    return color(x) == color(x+3*d) and color(x+d) == color(x+2*d)


def check_word(s):
    # Compare tuples directly, independently of the ternary encoding in Lean.
    n = 22**s
    table = [tuple(WORD[x // (22**i) % 22] for i in range(s)) for x in range(n)]
    assert len(set(table)) == 3**s
    color = lambda x: table[x % n]
    for x in range(n):
        for d in range(1, n):
            assert not symmetric(color, x, d)
    # Naively repeating a fixed word eventually fails in the interval.
    assert symmetric(color, 1, n)
    return n*(n-1)


if __name__ == "__main__":
    assert __debug__
    print("Cyclic subsets, orders 1 through 10", sum(check_density(n) for n in range(1, 11)))
    print("Nonzero-step cyclic tests at orders 22 and 484", check_word(1), check_word(2))
