"""ID 270. Exact local certificate for order 12. Python 3."""
from collections import Counter
from itertools import product


def tables():
    for a, b, c, d in product(range(5), repeat=4):
        t = (a, b, 4-a-b, c, d, 4-c-d, 4-a-c, 4-b-d, a+b+c+d-4)
        if min(t) >= 0:
            # Convert from row/column blocks to (A=i+j, B=i-j) blocks.
            yield tuple(t[3*((2*u+2*v) % 3) + ((2*u-2*v) % 3)]
                        for u, v in product(range(3), repeat=2))


def transpose(t):
    return tuple(t[3*j+i] for i, j in product(range(3), repeat=2))


def excess(t):
    return tuple(sum(t[i:i+3])-4 for i in (0, 3, 6))


def collisions(t):
    return sum(x*(x-1)//2 for x in t)


def main():
    all_tables = list(tables())
    assert len(set(all_tables)) == len(all_tables) == 120
    selected, free = [], []
    for t in all_tables:
        assert collisions(t) >= 3
        if collisions(t) == 3:
            free.append(t)
            assert sorted(excess(t)+excess(transpose(t))) == [-1, -1, 0, 0, 0, 2]
        for a in range(3):
            e = 8-excess(t)[a]
            assert collisions(t) >= 18-3*e
            if collisions(t) == 18-3*e:
                selected.append((a, e, t))
    print("minimum free types", len(free), "selected equality by error count",
          sorted(Counter(e for a,e,t in selected).items()))
    assert len(free) == 6 and len(selected) == 18

    # At a double mismatch, test every selected pair and their possible point.
    checks = Counter()
    for (a,e,t), (b,f,z) in product(selected, repeat=2):
        s = transpose(z)
        for u,v in product(range(3), repeat=2):
            h = 3*u+v
            if a == u or b == v or not t[h]*s[h]:
                continue
            # At a point in block (u,v), the sum of all 11 line tables
            # equals the number of eligible neighbors plus 11 copies of it.
            total = tuple(20 if u == i and v == j else
                          16 if u == i or v == j else 12
                          for i,j in product(range(3), repeat=2))
            rest = tuple(k-x-y for k,x,y in zip(total,t,s))
            # Each free line contributes 1 everywhere and a stripe of extras.
            # At this point nine extras are needed. All stripes must pass here.
            assert rest[h] == 18
            assert not any(all(rest[k] == m*R[k] + (9-m)*C[k]
                               for k in range(9)) for m in range(10)
                           for R in free if R[h] == 2
                           for C in free if C[h] == 2)
            checks[e,f] += 1
    print("double discrepancies excluded by selected errors", sorted(checks.items()))
    assert sum(checks.values()) == 144


if __name__ == "__main__":
    main()
