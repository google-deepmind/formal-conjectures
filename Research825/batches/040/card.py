"""Finite check of the disjoint-translate step for ID 249. Python 3.10+."""
from itertools import combinations
from collections import Counter

n = 13
G = range(n)
def mask(xs):
    return sum(1 << x for x in xs)
def translates(U):
    return [mask((x+t) % n for x in U) for t in G]

def packing(U):
    T = translates(U)
    edges = [mask((a,b)) for a,b in combinations(G,2) if not T[a] & T[b]]
    level = {2: edges}
    for size in range(3,5):
        level[size] = [mask(S) for S in combinations(G,size)
                       if all(not T[a] & T[b] for a,b in combinations(S,2))]
    return level

# Restrict to triples containing the anchor zero.
P = [packing((0,a,b)) for a,b in combinations(range(1,n),2)]
pairs = set()
all_edges = {mask(e) for e in combinations(G,2)}
for A,B in combinations(P,2):
    if set(A[2]) | set(B[2]) == all_edges:
        pairs.add(tuple(tuple(sorted(set(A[k]) | set(B[k]))) for k in (3,4)))

# A binary probe divides the translates into classes of sizes 6 and 7.
# A monochromatic disjoint packing has all anchors in one probe fiber.
counts = Counter()
for triples, fours in pairs:
    for color in combinations(G,6):
        F = mask(color)
        def mono(S):
            return S & F in (0,S)
        best = 4 if any(map(mono, fours)) else 3 if any(map(mono, triples)) else 2
        counts[best] += 1
print(len(pairs), sorted(counts.items()))
assert len(pairs) == 16 and counts == {3: 10764, 4: 16692}
