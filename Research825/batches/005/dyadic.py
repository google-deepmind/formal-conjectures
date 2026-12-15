"""ID 028. Necessary constraints for a dyadic colouring in six valuation layers."""
from itertools import product

V = [(j, u) for j in range(6) for u in range(1, 16, 2)]
star = len(V)
A = (1, 14, -2)
# For an edge with a star, the actual large integer may vary with the colour.
# This surrogate checks the arithmetic of the lifting rule only.
L = 1 << 20
edges = set()
for slots in product(range(star + 1), repeat=3):
    if slots.count(star) > 1:
        continue
    e = [V[i][0] + (s != 0) if i != star else 20 for s, i in enumerate(slots)]
    t = min(e)
    x, y, z = [V[i][1] << V[i][0] if i != star else L for i in slots]
    if (x + 14 * y - 2 * z) % (1 << (t + 4)):
        continue
    assert e.count(t) >= 2
    if e[2] == t:
        z = (x + 14 * y) // 2
    else:
        if slots[2] != star:
            z += L
        x = 2 * z - 14 * y
    assert x + 14 * y == 2 * z and min(x, y, z) > 0
    for i, n in zip(slots, (x, y, z)):
        if i == star:
            assert n == L
        else:
            j, u = V[i]
            assert n % (16 << j) == u << j
    edges.add(tuple(sorted(set(slots) - {star})))
print("Dyadic constraints", len(edges))
assert len(edges) == 2336
six = [(j % 3, u % 4) for j, u in V]
assert all(len({six[i] for i in edge}) > 1 for edge in edges)

# Assign vertices from left to right. At the last vertex of each edge
# forbid using a colour whose mask contains all other vertices of that edge.
prior = [[] for _ in V]
for edge in sorted(edges, key=lambda a: (len(a), a)):
    prior[edge[-1]].append(sum(1 << i for i in edge[:-1]))

def feasible(size, palette):
    calls = 0
    masks = [0] * palette
    def search(i):
        nonlocal calls
        calls += 1
        if i == size:
            return True
        for c, old in enumerate(masks):
            if all(old & m != m for m in prior[i]):
                masks[c] = old | (1 << i)
                if search(i + 1):
                    return True
                masks[c] = old
            if old == 0:
                break  # unused colours are interchangeable
        return False
    ok = search(0)
    if ok:
        assert sum(masks) == (1 << size) - 1
        assert all(not any(all(mask >> i & 1 for i in edge) for mask in masks)
                   for edge in edges if edge[-1] < size)
    print("vertices", size, "palette", palette, "calls", calls, "compatible", ok)
    return ok

assert feasible(40, 5)
assert not feasible(48, 5)
