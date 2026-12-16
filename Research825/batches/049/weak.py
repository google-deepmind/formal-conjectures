"""ID 299. Finite stress test only. Python 3.10+ standard library."""
from itertools import combinations
from math import comb

def covering(m, misses, limit):
    # Each m-bit selector gets caught when it agrees with a pattern
    # on at least m-misses rows. XOR translates any one pattern to 0.
    words = range(2**m)
    full = 2**(2**m) - 1
    balls = [sum(1 << x for x in words if (x ^ w).bit_count() <= misses)
             for w in words]
    for size in range(1, limit + 1):
        if balls[0].bit_count() * size < len(words):
            continue
        for tested, rest in enumerate(combinations(range(1, len(words)), size - 1), 1):
            mask = balls[0]
            for w in rest:
                mask |= balls[w]
            if mask == full:
                code = (0,) + rest
                assert all(any(sum((x >> i & 1) == (w >> i & 1)
                                   for i in range(m)) >= m-misses
                               for w in code) for x in words)
                return code
        assert tested == comb(len(words)-1, size-1)
        print("Rejected", tested, "normalized families of size", size)
    raise AssertionError("no cover within limit")

if __name__ == "__main__":
    for misses in (2,1):
        code = covering(5, misses, 7)
        print(5-misses, "required hits, minimum", len(code), "witness", code)
