"""ID 227. Exact reciprocal obstructions for symmetric quotients."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial, lcm, prod


def partitions(n, start=1):
    if not n:
        yield ()
    for k in range(start, n+1):
        for p in partitions(n-k, k):
            yield (k,) + p


def strip(n, p):
    i = 0
    while n % p == 0:
        n //= p
        i += 1
    return n, i


def supported(n):
    for p in partitions(n):
        c = prod(k**b * factorial(b) for k, b in Counter(p).items())
        if strip(strip(c, 2)[0], 3)[0] == 1:
            yield lcm(*p), c, p


def capacity(rows):
    # For each i, take the least admissible j, or skip if no row fits.
    # From the cutoff onward, all rows fit and the least j stays fixed.
    cutoff = max((c-1).bit_length() for _, c, _ in rows)
    cap = Q(0)
    corners = []
    for i in range(cutoff+1):
        options = []
        for a, c, _ in rows:
            odd, v = strip(a, 2)
            if i < v:
                continue
            j = strip(odd, 3)[1]
            while 2**i * 3**j < c:
                j += 1
            options.append(j)
        if options:
            j = min(options)
            if not corners or corners[-1][1] != j:
                corners.append((i, j))
            cap += Q(3, 2 * 2**i * 3**j) * (2 if i == cutoff else 1)
    return cap, corners


def mass(rows):
    return sum(Q(1,c) for _, c, _ in rows)


for n in range(7,13):
    all_rows = list(supported(n))
    if n == 7:
        assert mass(all_rows) == Q(47,72) < capacity(all_rows)[0] == Q(29,36)
        continue
    chosen = all_rows
    if n == 8:
        assert mass(all_rows) == Q(251,384) > capacity(all_rows)[0] == Q(65,108)
        chosen = [r for r in all_rows if r[0] % 6 == 0]
    if n == 9:
        assert mass(all_rows) == Q(6775,10368) < capacity(all_rows)[0] == Q(3,4)
        chosen = [r for r in all_rows if (r[0] % 6 == 0 and r[1] >= 24)
                  or (r[0] % 4 == 0 and r[1] >= 32)]
    upper, corners = capacity(chosen)
    assert mass(chosen) >= upper
    print('227 n, selected, mass, capacity, corners', n, len(chosen), mass(chosen), upper, corners)
