"""ID 211: exact counts in a relaxed 16-cell eastern channel."""
from collections import deque


def graph(w, k):
    """Bit 0 is position 1. At each tick allow either exterior bit."""
    m = 1 << k

    def advance(x, c):
        y = ((2*x+c) ^ (x | (x >> 1))) % m
        yield y
        if x < m//2:
            yield y ^ (m//2)

    by = []
    for x in range(m):
        s = {(0, x)}
        for c in w:
            s = {(2*z + ((y & 1) if c == 0 else 0), u)
                 for z, y in s for u in advance(y, c)}
        by.append(s)
    return by


def core(g):
    indeg = [0]*len(g)
    for edges in g:
        for _, u in edges:
            indeg[u] += 1
    q = deque(x for x, d in enumerate(indeg) if not d)
    while q:
        for _, x in g[q.popleft()]:
            indeg[x] -= 1
            if indeg[x] == 0:
                q.append(x)
    return frozenset(i for i, d in enumerate(indeg) if d)


def count(w, k, n):
    g = graph(w, k)
    start = core(g)
    idx = {start: 0}
    todo = [start]
    edges = []
    for A in todo:
        d = {}
        for y in A:
            for z, x in g[y]:
                d.setdefault(z, set()).add(x)
        row = []
        for v in d.values():
            B = frozenset(v)
            if B not in idx:
                idx[B] = len(todo)
                todo.append(B)
            row.append(idx[B])  # retain distinct labels even for equal targets
        edges.append(row)
    totals = [1]*len(todo)
    for _ in range(n):
        totals = [sum(totals[y] for y in row) for row in edges]
    return len(start), len(todo), totals[0]


def check():
    expected = {
        '01': (6432, 1287, 133),
        '001': (3574, 447, 166),
        '011': (4611, 852, 220),
    }
    for w, (a, b, d) in expected.items():
        size, sets, ways = count(tuple(map(int, w)), 16, 600)
        print('211', w, size, sets, ways, ways.bit_length())
        assert (size, sets, ways.bit_length()) == (a, b, d)
        assert ways**8 < 2**(600*len(w))
    # In a length-T prefix, compute the smallest possible N+p for each p.
    # Bit t of col is the center at time t. Bit j of row is position j-t.
    T = 65536
    row, col = 1, 0
    for t in range(T):
        col |= ((row >> t) & 1) << t
        row = (row << 2) ^ ((row << 1) | row)
    assert col % 256 == 59
    best = min(((col ^ (col >> p)) & ((1 << (T-p))-1)).bit_length()+p
               for p in range(1, T+1))
    print('211 prefix length, minimum N+p', T, best)
    assert best == 65518


if __name__ == '__main__':
    check()
