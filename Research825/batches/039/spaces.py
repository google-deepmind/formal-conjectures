"""ID 246. Finite analogue of the joint-fiber criterion. Python 3.10+."""
from collections import Counter
from itertools import combinations
from math import comb


def translate(mask, offset):
    return sum(((mask >> (x ^ offset)) & 1) << x for x in range(16))


def min_largest(columns, k):
    # Translating all offsets just permutes the rows, so fix the first offset at 0.
    best = 16
    for extra in combinations(range(1, 16), k - 1):
        cells = [columns[0], columns[0] ^ 65535]
        for offset in extra:
            new = []
            for c in cells:
                part = c & columns[offset]
                if part:
                    new.append(part)
                if c ^ part:
                    new.append(c ^ part)
            cells = new
        assert sum(c.bit_count() for c in cells) == 16
        best = min(best, max(c.bit_count() for c in cells))
        if best == max(1, 16 >> k):
            break
    return best


def main():
    seen = set()
    counts = Counter()
    for support in combinations(range(16), 8):
        mask = sum(1 << x for x in support)
        if mask in seen:
            continue
        cols = [translate(mask, g) for g in range(16)]
        # Period subgroup and all joint fiber sizes are invariant under
        # translation and complement of the original Boolean function.
        orbit = set(cols) | {c ^ 65535 for c in cols}
        assert not seen.intersection(orbit)
        seen.update(orbit)
        periods = cols.count(mask)
        profile = tuple(min_largest(cols, k) for k in (3, 4, 5))
        assert periods <= profile[2] <= profile[1] <= profile[0]
        counts[periods, profile] += len(orbit)
    assert sum(counts.values()) == len(seen) == comb(16, 8)
    print("periods (M3, M4, M5) number of balanced functions")
    for (periods, profile), n in sorted(counts.items()):
        print(periods, profile, n)


if __name__ == "__main__":
    main()
