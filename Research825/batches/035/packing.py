"""ID 222. Exhaustive small grids and explicit product-boundary packings."""
from fractions import Fraction
from itertools import combinations, permutations, product


def edge(x, y):
    return tuple(sorted((x, y)))


def rows(p, q):
    return [[(i, j) for j in range(q) if i or j] for i in range(p)]


def graph(groups, start):
    # Exchange two internal edges for two edges between groups.
    g = {edge(a, b) for r in groups for a, b in combinations(r, 2)}
    for i in range(start, len(groups) - 1, 2):
        a, b = groups[i][1:3]
        c, d = groups[i+1][1:3]
        g.remove(edge(a, b))
        g.remove(edge(c, d))
        g.update((edge(a, d), edge(b, c)))
    return g


def degree(g):
    counts = {}
    for pair in g:
        for x in pair:
            counts[x] = counts.get(x, 0) + 1
    return max(counts.values())


def images(groups, g):
    for perm in product(*(permutations(r) for r in groups)):
        pi = {a: b for r, s in zip(groups, perm) for a, b in zip(r, s)}
        yield {edge(pi[a], pi[b]) for a, b in g}


def columns(p, q):
    return [[(i, j) for j, i in c] for c in rows(q, p)]


def small():
    r, c = rows(3, 3), columns(3, 3)
    reds, blues = list(images(r, graph(r, 1))), list(images(c, graph(c, 1)))
    counts = [0, 0, 0, 0]
    for h, f in product(reds, blues):
        a = any(u[1] == v[1] for u, v in h)
        b = any(u[0] == v[0] for u, v in f)
        cross = any(u[0] != v[0] and u[1] != v[1] for u, v in h & f)
        counts[0] += 1
        counts[1] += not (a or b)
        counts[2] += not (a or b or cross)
        counts[3] += not (h & f)
        if not (a or b or cross):
            assert not (h & f)
    print("222 total, pass single-color tests, pass all tests, pack", counts)
    return counts


def large():
    x = Fraction(7, 100)*Fraction(11, 9)**4
    assert x*(1+x) < Fraction(2, 11)
    for p, q in ((16, 16), (16, 41), (37, 19)):
        r, c = rows(p, q), columns(p, q)
        assert sorted(sum(r, [])) == sorted(sum(c, []))
        h, f = graph(r, 1), graph(c, 2)
        assert degree(h) == q-1 and degree(f) == p-1
        assert (degree(h)+1)*(degree(f)+1) == len(sum(r, []))+1
        assert all(100 <= 7*len(g) for g in r+c)
        assert not (h & f)
        print("222 one-hole grid, order, red and blue sizes", p, q, p*q-1, len(h), len(f))


if __name__ == "__main__":
    assert small() == [5184, 1296, 1024, 1520]
    large()
