"""ID 035. Exact plane and ternary checks. Python 3, standard library only."""
from itertools import product


def counts(n, total, cap):
    if n == 0:
        if total == 0:
            yield ()
        return
    for j in range(max(0, total - cap * (n - 1)), min(cap, total) + 1):
        for v in counts(n - 1, total - j, cap):
            yield (j,) + v


def coeff(profile, p, omit):
    # Polynomial in t=X/Y, retaining degrees at most p-1.
    v = [1] + [0] * (p - 1)
    for a in range(p):
        for _ in range(profile[a] - int(a == omit)):
            v = [(-a * v[0]) % p] + [
                (v[i - 1] - a * v[i]) % p for i in range(1, p)]
    # Direction p contributes Y, which dehomogenizes to 1.
    return v[-1]


def upper(p):
    cases = 0
    for v in counts(p+1, 2*p-1, p):
        assert any(coeff(v, p, j) for j in range(p+1) if v[j])
        cases += 1
    print('F_%d^2 deletion profiles checked' % p, cases)


def sums(cols, p):
    s = {(0, 0)}
    for a, b in cols:
        s |= {((x + a) % p, (y + b) % p) for x, y in s}
    return s


def lower(p):
    std = [(1, 0), (0, 1)]
    cols = std * (p-2) + [(1, 1), (1, -1)]
    assert set(product(range(p), repeat=2)) - sums(cols, p) == {(0, p-1)}
    assert len(sums(cols + std, p)) == p*p
    print('F_%d^2 hole with p-1 bases' % p, (0, p-1))



def ternary_four():
    """Normalize cube one. Exclude an affine copy of cube three in the holes."""
    from itertools import combinations
    from collections import Counter
    space = list(product(range(3), repeat=4))
    idx = {x:i for i,x in enumerate(space)}
    dirs = [x for x in space if any(x) and next(a for a in x if a)==1]
    add = [[idx[tuple((a+b)%3 for a,b in zip(v,w))] for w in space]
           for v in dirs]
    std = {idx[x] for x in product(range(2),repeat=4)}
    planes = [{i for i,x in enumerate(space) if (x[j],x[k])==(a,b)}
              for j,k in combinations(range(4),2) for a,b in product(range(3),repeat=2)]
    dist = Counter()
    for B in combinations(add,4):
        t = {0}
        for m in B:
            t |= {m[i] for i in t}
        if len(t) != 16:
            continue
        s = std.copy()
        for m in B:
            s |= {m[i] for i in s}
        dist[len(s)] += 1
        if len(s) <= 65:
            holes = set(range(81)) - s
            assert len(holes) == 17
            inside = [u for u in planes if u <= holes]
            assert any(u | v == holes for u,v in combinations(inside,2))
    assert dist == {81:42219, 79:6048, 77:3456, 75:3240, 78:3024, 72:2718,
                    80:1296, 76:984, 70:192, 64:3}
    print('F_3^4 projective bases, exceptional pairs', sum(dist.values()), dist[64])


if __name__ == '__main__':
    ternary_four()
    for p in (2, 3, 5, 7):
        upper(p)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        lower(p)
