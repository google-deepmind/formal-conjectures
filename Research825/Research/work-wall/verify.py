"""Finite witness audit for Written on the Wall II. Python 3, no dependencies."""
from itertools import combinations
from functools import lru_cache


def graph(n, edges):
    g = [set() for _ in range(n)]
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        g[a].add(b)
        g[b].add(a)
    seen = {0}
    for _ in range(n):
        seen |= set().union(*(g[i] for i in seen))
    assert len(seen) == n
    return g


def matching(g, vertices):
    @lru_cache(None)
    def opt(s):
        if not s:
            return 0
        a = min(s)
        t = s - {a}
        return max([opt(t)] + [1 + opt(t - {b}) for b in t & g[a]])
    return opt(frozenset(vertices))


def minimum(g, total=False):
    for k in range(len(g) + 1):
        for chosen in combinations(range(len(g)), k):
            s = set(chosen)
            if total:
                if all(t & s for t in g):
                    return k, chosen
            elif all(i in s or len(t & s) >= 2 for i, t in enumerate(g)):
                return k, chosen
    raise AssertionError('no solution')


def check_402():
    edges = [(0, 1)] + [(h, z) for h in (0, 1) for z in (2, 3)]
    for h in (0, 1):
        edges += list(combinations([h, 4 + 2*h, 5 + 2*h], 2))
        edges += [(x, y) for x in range(8+4*h, 12+4*h) for y in (h, 2, 3)]
    g = graph(16, edges)
    degree = list(map(len, g))
    low = {i for i,d in enumerate(degree) if d == min(degree)}
    high = {i for i,d in enumerate(degree) if d == max(degree)}
    a = sum(not (g[i] & low) for i in low)
    b = sum(len(t & high) == 1 for t in g)
    total, d = minimum(g, total=True)
    gamma, s = minimum(g)
    assert (a, b, total, gamma) == (0, 0, 2, 5)
    assert gamma > 2*(a+b+total)
    print('402', degree, sorted(low), sorted(high), total, d, gamma, s, '5 > 4')


# A 9-vertex block. Its only possible external neighbor touches vertex 7.
BLOCK = [(0,5),(0,7),(1,2),(1,5),(1,6),(2,4),(2,8),
         (3,7),(3,8),(4,5),(4,6),(6,8)]


def check_392e():
    b = graph(9, BLOCK)
    attempts = 0
    for chosen in combinations(range(9), 4):
        s = set(chosen)
        assert any(i not in s and len(t & s) + int(i == 7) < 2
                   for i,t in enumerate(b))
        attempts += 1
    assert attempts == 126
    edges = [(18,19)]
    for k in (0, 9):
        edges += [(k+a,k+c) for a,c in BLOCK] + [(k+7,18)]
    g = graph(20, edges)
    degree = list(map(len, g))
    low = {i for i,d in enumerate(degree) if d == min(degree)}
    n2 = set().union(*(g[i] for i,d in enumerate(degree) if d == 2))
    mu, local = matching(g,range(20)), matching(g,n2)
    gamma, s = minimum(g)
    assert low == {19} and n2 == {5,7,8,14,16,17}
    assert (mu,local,gamma) == (9,0,11)
    assert gamma > mu + local + len(low)
    print('392e', degree, sorted(low), sorted(n2), mu, local, gamma, s, '11 > 10')


if __name__ == '__main__':
    check_402()
    check_392e()


def block_system(k, leaf_counts):
    """Empty leaf_counts uses the direct 15-leaf construction."""
    h = 9*k
    edges = []
    for offset in range(0, h, 9):
        edges.extend((x+offset,y+offset) for x,y in BLOCK)
        edges.append((offset+7,h))
    if leaf_counts:
        supports = list(range(h+1,h+1+len(leaf_counts)))
        n = h+1+len(supports)
        for t, count in zip(supports,leaf_counts):
            edges.append((h,t))
            edges.extend((t,i) for i in range(n,n+count))
            n += count
    else:
        n = h+16
        edges.extend((h,i) for i in range(h+1,n))
    return graph(n,edges)


def check_bigger():
    from collections import Counter
    for target,k,leaf_counts in [('392f',4,[2,2]), ('395a',2,[])]:
        g = block_system(k,leaf_counts)
        n = len(g)
        vertices = set(range(n))
        degree = list(map(len,g))
        freq = Counter(degree)
        low = {i for i in vertices if degree[i] == 1}
        near = set().union(*(g[i] for i in low))
        x = {i for i in vertices if len(g[i] & near)==1}
        n2 = set().union(*(g[i] for i in vertices if degree[i]==2))
        assert matching(g,n2)==0
        # The 126 checks in check_392e establish this lower bound blockwise.
        lower = len(low)+5*k
        if target=='392f':
            bound = matching(g,vertices)+len(x)
            assert x == low and len(x)==4
            assert lower==24 and bound==23
        else:
            assert freq[1]==15 and all(freq[1]>freq[d] for d in freq if d!=1)
            bound = matching(g,vertices-low)+freq[1]
            assert lower==25 and bound==24
        assert lower>bound
        print(target,n,'vertices',dict(freq),'lower bound',lower,'>',bound)


if __name__ == '__main__':
    check_bigger()


def check_shared():
    from collections import Counter
    g = block_system(4,[15,15])
    n = len(g)
    vertices = set(range(n))
    degree = list(map(len,g))
    assert n == 69 and Counter(degree) == {1:30,2:8,3:28,6:1,16:2}
    low = {i for i in vertices if degree[i] == 1}
    near = set().union(*(g[i] for i in low))
    x = {i for i in vertices if len(g[i] & near)==1}
    n2 = set().union(*(g[i] for i in vertices if degree[i]==2))
    assert x == low and len(x)==30
    assert matching(g,n2)==0
    assert matching(g,vertices) == 19
    assert matching(g,vertices-low) <= 19
    lower = len(low)+4*5
    assert lower == 50 and lower > 19+len(low)
    print('392e, 392f, 395a shared graph:',n,'vertices, lower bound 50 > 49')


if __name__ == '__main__':
    check_shared()
