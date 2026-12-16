"""ID 280. Exact query-cost and coverage tests for black-box UP completion."""
from itertools import combinations
from math import comb


def check(n, q, table, certificate):
    # The only certificate is a choice of one of two arcs.
    split = (n+1)//2
    arc = range(split) if certificate == 0 else range(split, n)
    probes = set()
    for i in arc:
        probes.add(i)
        if table >> i & 1:
            required = {(i-j) % n for j in range(q)}
            assert probes <= required
            return all(not (table >> k & 1) for k in required if k != i), len(required)
    return False, len(probes)


def replay(n, q):
    accepted = 0
    weights = [0]*(n+1)
    peak = 0
    for table in range(1 << n):
        found = []
        for cert in (0, 1):
            ok, cost = check(n, q, table, cert)
            if ok:
                found.append(cert)
            peak = max(peak, cost)
        assert len(found) <= 1
        if not table or table & (table-1) == 0:
            assert len(found) == int(bool(table))
        accepted += len(found)
        weights[bin(table).count("1")] += len(found)
    assert peak == q and accepted == n << (n-q)
    assert weights[1:] == [n*comb(n-q, k) for k in range(n)]
    return accepted


def orientations(n):
    edges = list(combinations(range(n), 2))
    peak = n+1
    count = 0
    for bits in range(1 << len(edges)):
        loads = [1]*n
        for k, edge in enumerate(edges):
            loads[edge[bits >> k & 1]] += 1
        worst = max(loads)
        if worst < peak:
            peak, count = worst, 1
        elif worst == peak:
            count += 1
    assert peak == n//2 + 1
    return peak, count


if __name__ == "__main__":
    for n in range(1, 7):
        print("N, optimum, minimizing orientations", n, *orientations(n))
    runs = 0
    for n in range(1, 13):
        for q in range(n//2+1, n+1):
            coverage = replay(n, q)
            runs += 1 << n
            if q == n//2 + 1:
                print("N, q, accepted, extra", n, q, coverage, coverage-n)
    print("table/budget pairs", runs)
