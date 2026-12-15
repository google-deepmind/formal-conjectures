"""Independent integer and finite-set checks for archive rows 687, 691 and 765.

Run with Python 3.10+ without optimization. Requires only the standard library.
"""
from itertools import combinations
from math import isqrt


def boxes(volume):
    # For sorted triples, the first and second edges are bounded as below.
    a = 1
    while a**3 <= volume:
        if volume % a == 0:
            q = volume // a
            for b in range(a, isqrt(q) + 1):
                if q % b == 0:
                    c = q // b
                    yield q + a * (b + c), (a, b, c)
        a += 1


def check_box(volume, expected, witnesses):
    all_boxes = list(boxes(volume))
    best = min(area for area, _ in all_boxes)
    minima = [t for area, t in all_boxes if area == best]
    assert len(minima) == 2 and best == expected and minima == witnesses
    print(f"volume {volume}, {len(all_boxes)} sorted boxes, minimum half-area {best}, {minima}")


def wow402():
    u, v, z, w = range(4)
    V = set(range(16))
    edges = [(u, v), (u, w), (u, z), (v, w), (v, z)]
    for x, y, hub in [(4, 5, u), (6, 7, v)]:
        edges.extend([(x, y), (x, hub), (y, hub)])
    for i in range(8, 16):
        edges.extend([(i, z), (i, w), (i, u if i < 12 else v)])
    adj = {i: set() for i in V}
    for i, j in edges:
        assert i != j and j not in adj[i]
        adj[i].add(j)
        adj[j].add(i)
    reach = {u}
    for _ in range(len(V) - 1):
        reach.update(set().union(*(adj[i] for i in reach)))
    assert reach == V
    d = {i: len(adj[i]) for i in V}
    A = {i for i in V if d[i] == min(d.values())}
    B = {i for i in V if d[i] == max(d.values())}
    iso = sum(not bool(adj[i] & A) for i in A)
    one = sum(len(adj[i] & B) == 1 for i in V)
    assert A == {4, 5, 6, 7} and B == {z, w} and (iso, one) == (0, 0)
    # Exhaust all 2^16 subsets, counting each optimum directly.
    best_total = best_two = len(V) + 1
    for s in range(len(V) + 1):
        for D in map(set, combinations(V, s)):
            if all(adj[i] & D for i in V):
                best_total = min(best_total, s)
            if all(len(adj[i] & D) >= 2 for i in V - D):
                best_two = min(best_two, s)
    assert (best_total, best_two) == (2, 5)
    rhs = 2 * (iso + one + best_total)
    assert best_two > rhs
    print(f"WOW 402, {len(V)} vertices, {len(edges)} edges, 2-domination {best_two} > RHS {rhs}")


def wow392e():
    adj = [{j for j in range(9) if bits >> j & 1}
           for bits in (160, 100, 274, 384, 100, 19, 274, 9, 76)]
    V = set(range(9))
    assert all(i not in adj[i] for i in V)
    assert all((j in adj[i]) == (i in adj[j]) for i in V for j in V)
    reach = {7}
    for _ in range(8):
        reach.update(set().union(*(adj[i] for i in reach)))
    assert reach == V
    A2 = {i for i in V if len(adj[i]) + (i == 7) == 2}
    neighbors = set().union(*(adj[i] for i in A2))
    assert A2 == {0, 3} and neighbors == {5, 7, 8}
    assert all(not neighbors & adj[i] for i in neighbors)
    # A selected hub can only help. Check all 512 subsets of one copy.
    best = 9
    for s in range(10):
        for D in map(set, combinations(V, s)):
            if all(len(adj[i] & D) + (i == 7) >= 2 for i in V - D):
                best = min(best, s)
    assert best == 5
    D = {0, 1, 4, 7, 8}
    assert all(len(adj[i] & D) >= 2 for i in V - D) and 7 in D
    print("WOW 392e, each block requires 5, plus the pendant vertex, total 11")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check_box(3_232_819_590, 6_644_911, [(1183, 1617, 1690), (1274, 1365, 1859)])
    check_box(136_541_609_120, 81_424_988, [(3838, 5656, 6290), (4040, 4921, 6868)])
    wow402()
    wow392e()
