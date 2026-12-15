"""Finite tests for entries 147, 154, 155 and 160-161. Python 3, no dependencies."""
from collections import Counter
from itertools import product, combinations
from math import isqrt


def partitions(n):
    numbers, hits, fact = [1], [], 1
    for i in range(1, n + 1):
        p, k = 0, 1
        while (a := k*(3*k-1)//2) <= i:
            b = a+k
            p += (-1 if k % 2 == 0 else 1)*(numbers[i-a]+(numbers[i-b] if i >= b else 0))
            k += 1
        numbers.append(p)
        fact *= i
        if fact % p == 0:
            hits.append(i)
    print("147 · n in [1,%s] with p(n) dividing n!" % n, hits)
    assert max(hits) == 39


def complexity(k):
    cost = [0, 1]
    for m in range(2, 2**k + 1):
        s = min(cost[i] + cost[m-i] for i in range(1, m//2+1))
        for i in range(2, isqrt(m)+1):
            if m % i == 0:
                s = min(s, cost[i] + cost[m//i])
        cost.append(s)
    vals = [cost[2**i] for i in range(1, k+1)]
    assert vals == list(range(2, 2*k+1, 2))
    print("154 · complexity(2^k) for k=1..%s" % k, vals)


def tick(s):
    n = Counter((x+i, y+j) for x,y in s for i,j in product((-1,0,1), repeat=2) if i or j)
    return frozenset(p for p,r in n.items() if r == 3 or (r == 2 and p in s))


def witness(s, window, limit=36):
    seen = {s}
    initial = s & window
    for _ in range(limit):
        s = tick(s)
        if s & window == initial:
            return False
        if s in seen:
            return True
        seen.add(s)
    return False


def life():
    # A cycle of full boards, after an initial transient, rules out every positive return.
    points = list(product(range(3),repeat=2))
    window = frozenset(points)
    ring = sorted(set(product(range(-1,4),repeat=2)) - window)
    stats = Counter()
    for i in range(1,512):
        live = frozenset(p for j,p in enumerate(points) if i & (1<<j))
        for count in range(3):
            if any(witness(live.union(extra),live) for extra in combinations(ring,count)):
                stats[count] += 1
                break
        else:
            raise AssertionError(("unresolved initial pattern",i))
    print("155 · all nonempty 3x3 patterns with no-return witnesses, by number of external cells",dict(stats))


def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def restricted(N):
    s, p, a, b = 0, 1, 0, 0
    for n in range(1,N+1):
        p += 1
        while not prime(p):
            p += 1
        s += p
        a += prime(s)
        b += (n%2 == 0 and prime(s))
        assert a == b + 1
    print("160 / 161 · parity identity to",N,"counts",a,b)


if __name__ == "__main__":
    partitions(10000)
    complexity(13)
    restricted(2000)
    life()
