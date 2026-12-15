"""ID 034. Exhaust all partitions of intervals up to 10, ignoring colour labels."""


def partitions(n, blocks=(), j=1):
    if j > n:
        yield blocks
        return
    for i, block in enumerate(blocks):
        yield from partitions(n, blocks[:i]+(block+(j,),)+blocks[i+1:], j+1)
    yield from partitions(n, blocks+((j,),), j+1)


def free(block):
    return not any(x < z and (x+z)%2 == 0 and (x+z)//2 in block
                   for x in block for z in block)


for n, bell in enumerate([1,1,2,5,15,52,203,877,4140,21147,115975]):
    if n == 0:
        continue
    groups = [tuple(j+1 for j in range(n) if (mask >> j) & 1)
              for mask in range(1,1 << n)]
    r3 = max(len(b) for b in groups if free(b))
    sums = {b: {a+c for a in b for c in b if a < c} for b in groups}
    minima = [2*n]*n
    count = 0
    for P in partitions(n):
        U = set().union(*(sums[b] for b in P))
        D = {s//2 for s in U if s%2 == 0}
        assert all(free(set(b)-D) for b in P)
        assert len(D)+len(P)*r3 >= n
        k = len(P)
        minima[k-1] = min(minima[k-1],len(U))
        count += 1
    assert count == bell
    print('Green 25', n, 'r3', r3, 'partitions', count, 'minima', minima)
