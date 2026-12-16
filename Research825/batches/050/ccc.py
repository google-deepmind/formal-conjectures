"""Finite two-level sequential witnesses, with shared terminals allowed within one witness."""
from itertools import combinations
from collections import Counter

pairs = [sum(1 << x for x in p) for p in combinations(range(4), 2)]
subsets = sorted(range(256), key=int.bit_count)
stats = Counter()
for graph in range(1 << 16):
    rows = [(graph >> (4*i)) & 15 for i in range(4)]
    options = [[p << 4 for p in pairs if p & row == p] for row in rows]
    witnesses = {a | b | (1 << i) | (1 << j)
                 for i, j in combinations(range(4), 2)
                 for a in options[i] for b in options[j]}
    # Disjoint witnesses consume two of four intermediates each.
    packing = int(bool(witnesses)) + int(any(not a & b for a, b in combinations(witnesses, 2)))
    cover = next(mask.bit_count() for mask in subsets if all(mask & w for w in witnesses))
    # Evaluate reachability independently after deleting the cheapest blocker.
    def survives(mask):
        return sum(not (mask >> i) & 1 and (row & ~(mask >> 4)).bit_count() >= 2
                   for i, row in enumerate(rows)) >= 2
    assert cover == next(mask.bit_count() for mask in subsets if not survives(mask))
    assert packing <= cover <= 3
    stats[packing, cover] += 1
print("300 (packing, deletion cost) histogram", sorted(stats.items()))
assert sum(stats.values()) == 65536
