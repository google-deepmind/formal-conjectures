"""ID 352. Compare exact reset BFS, a level count, and a mass-jump certificate."""
from collections import Counter
from itertools import product
from math import gcd


def analyze(letters):
    n = len(letters[0])
    full = (1 << n) - 1
    subsets = range(full + 1)
    image = [[sum(1 << j for j in {a[i] for i in range(n) if s >> i & 1})
              for s in subsets] for a in letters]
    pre = [[sum(1 << i for i in range(n) if s >> a[i] & 1)
            for s in subsets] for a in letters]
    for edges in (image, pre):
        s = 1
        for _ in range(n - 1):
            s = s | edges[0][s] | edges[1][s]
        if s != full:
            return 'non-SC'
    front, seen, dist = {full}, {full}, 0
    while front and not any(s.bit_count() == 1 for s in front):
        front = {a[s] for s in front for a in image} - seen
        seen |= front
        dist += 1
    if not front:
        return 'non-sync'

    # Count directed in-trees by choosing one outgoing edge at each non-root.
    weights = []
    for r in range(n):
        count = 0
        for choices in product(range(2), repeat=n - 1):
            choice = choices[:r] + (0,) + choices[r:]
            reached = {r}
            for _ in range(n - 1):
                reached |= {i for i in range(n) if letters[choice[i]][i] in reached}
            count += len(reached) == n
        weights.append(count)
    weights = [x // gcd(*weights) for x in weights]
    assert min(weights) > 0
    mass = [sum(x for i, x in enumerate(weights) if s >> i & 1) for s in subsets]
    assert all(2 * mass[s] == sum(mass[a[s]] for a in pre) for s in subsets)
    lo, hi = max(weights), sum(weights)
    layers = {}
    for s in range(1, full):
        if mass[s] >= lo:
            layers.setdefault(mass[s], []).append(s)
    opt = [mass]
    for _ in range(n - 1):
        opt.append([max(opt[-1][a[s]] for a in pre) for s in subsets])
    cost = {hi: 0}
    baseline = 0
    for z in sorted(layers, reverse=True):
        candidates = [[(i, m[s]) for i, m in enumerate(opt) if m[s] > z]
                      for s in layers[z]]
        assert all(candidates)
        baseline += max(c[0][0] for c in candidates)
        cost[z] = max(cost[min(cost)],
                      max(min(i + cost[u] for i, u in c) for c in candidates))
    assert dist <= cost[lo] <= baseline
    return dist, cost[lo], baseline, tuple(weights)


if __name__ == '__main__':
    n = 5
    a = (1, 2, 3, 3, 0)
    limit = (n - 1) ** 2
    totals = Counter()
    best = None
    for b in product(range(n), repeat=n):
        result = analyze((a, b))
        if isinstance(result, str):
            totals[result] += 1
            continue
        d, c, base, weights = result
        totals['SC-sync'] += 1
        totals['BFS-within'] += d <= limit
        totals['jump-within'] += c <= limit
        totals['baseline-within'] += base <= limit
        best = max(best or (), (c, d, base, weights, b))
    print(dict(totals))
    print('max (certificate, distance, level sum, weights, b)', best)
    for n in range(3, 10):
        result = analyze((tuple(range(1, n)) + (0,), tuple(range(n - 1)) + (0,)))
        print('C', n, result)
        assert result[:3] == ((n-1)**2, n*n - n - 1, n*n - n - 1)
