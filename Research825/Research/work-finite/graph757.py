"""Exact check of the order-48 witness for TxGraffiti conjecture 3.

Graph data from ipitchford/txgraffiti-order48-successor at commit
46a53247cedfcba35b0e2b59474d0099eb962b36, counterexample.edgelist.
The algorithm below uses no external certificate and no SAT or ILP solver.
"""
from functools import lru_cache

EDGE_LIST = """0 1
0 31
0 40
1 32
1 39
2 3
2 25
2 46
3 36
3 44
4 5
4 38
4 42
5 6
5 43
6 7
6 42
7 35
7 38
8 9
8 13
8 32
9 35
9 38
10 11
10 43
10 47
11 34
11 37
12 13
12 32
12 35
13 39
14 15
14 44
14 46
15 33
15 37
16 17
16 40
16 41
17 31
17 36
18 19
18 41
18 45
19 40
19 44
20 21
20 31
20 39
21 34
21 47
22 23
22 36
22 41
23 30
23 45
24 25
24 30
24 33
25 45
26 27
26 37
26 46
27 30
27 34
28 29
28 42
28 43
29 33
29 47
"""


def vertices(bits):
    while bits:
        least = bits & -bits
        yield least.bit_length() - 1
        bits ^= least


def check():
    n = 48
    full = (1 << n) - 1
    edges = [tuple(map(int, row.split())) for row in EDGE_LIST.splitlines() if row]
    if len(set(edges)) != 72 or not all(0 <= a < b < n for a, b in edges):
        raise ValueError("Invalid edges")
    closed = [1 << i for i in range(n)]
    for a, b in edges:
        closed[a] |= 1 << b
        closed[b] |= 1 << a
    if not all(bits.bit_count() == 4 for bits in closed):
        raise ValueError("Not cubic")
    matching = [(2*i, 2*i+1) for i in range(15)]
    if not set(matching) <= set(edges) or not all(a < 30 for a, b in edges):
        raise ValueError("Matching not maximal")

    @lru_cache(maxsize=None)
    def find(u, budget):
        if not u:
            return ()
        if u.bit_count() > 4 * budget:
            return None
        pivot = min(vertices(u), key=lambda v: (closed[v] & u).bit_count())
        for w in vertices(u & closed[pivot]):
            tail = find(u & ~closed[w], budget - 1)
            if tail is not None:
                return (w,) + tail
        return None

    if find(full, 15) is not None:
        raise ValueError("Unexpected small independent dominating set")
    print("No independent dominating set of size <= 15.", find.cache_info())
    witness = find(full, 16)
    if witness is None or len(witness) != 16:
        raise ValueError("Missing sharpness witness")
    covered = 0
    for v in witness:
        if covered & (1 << v):
            raise ValueError("Not independent")
        covered |= closed[v]
    if covered != full:
        raise ValueError("Not dominating")
    print("Independent dominating set", sorted(witness))
    print("i(G) = 16. The maximal matching gives saturation number <= 15.")


if __name__ == "__main__":
    check()
