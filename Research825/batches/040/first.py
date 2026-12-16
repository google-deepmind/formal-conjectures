"""Finite translation blocks for ID 248. Run with Python 3.10+."""
from collections import Counter
from itertools import combinations
from functools import lru_cache


def profile(n, m):
    # All m-element sets of translations, normalized to include identity.
    counts = Counter()
    for tail in combinations(range(1, n), m-1):
        translations = (0,) + tail
        blocks = [sum(1 << ((x + t) % n) for t in translations)
                  for x in range(n)]
        conflicts = [sum(1 << y for y, b in enumerate(blocks) if a & b)
                     for a in blocks]

        @lru_cache(None)
        def pack(available):
            if not available:
                return ()
            bit = available & -available
            x = bit.bit_length() - 1
            keep = (x,) + pack(available & ~conflicts[x])
            skip = pack(available ^ bit)
            return max(keep, skip, key=len)

        # A maximum packing can be translated to contain the block at 0.
        whole = (1 << n) - 1
        best = (0,) + pack(whole & ~conflicts[0])
        assert all(not blocks[x] & blocks[y] for x, y in combinations(best, 2))
        assert len(best)*m <= n <= len(best)*conflicts[0].bit_count()
        # Independent direct check of maximal size for the small instance.
        if n == 13:
            direct = max(k for k in range(1, n//m + 1)
                         if any(all(not blocks[x] & blocks[y]
                                    for x, y in combinations(p, 2))
                                for p in combinations(range(n), k)))
            assert len(best) == direct
        counts[len(best)] += 1
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    for n, m in ((13, 3), (19, 4), (23, 4), (29, 5)):
        print(n, m, profile(n, m))
