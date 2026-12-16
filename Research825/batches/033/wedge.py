"""ID 214. Formal wedge expansion on linear factors and variables, over the integers."""
from itertools import combinations
from math import comb
from collections import Counter

def expand(rows):
    # Positive labels are x_i. A negative label denotes a linear factor.
    terms = {(): 1}
    for row in rows:
        nxt = Counter()
        for mon, c in terms.items():
            for a, b in row.items():
                if a in mon or (a < 0 and mon and mon[0] < 0):
                    continue
                sign = (-1) ** sum(y > a for y in mon)
                nxt[tuple(sorted(mon+(a,)))] += c*b*sign
        terms = {u: v for u,v in nxt.items() if v}
    return Counter(terms)

def check(d):
    xs = list(range(1, d+1))
    # Expansion of B below.
    B = expand([{j:1,d-1:-1} for j in xs[:-2]] + [{d:1}])
    ans = Counter()
    ans.subtract(B)
    wanted = Counter()
    for i in xs[:-1]:
        T = [x for x in xs if x != i]
        eps = B[tuple(T)]
        assert abs(eps) == 1
        rows = []
        for pos, j in enumerate(T):
            row = {j:1}
            if i < j:
                f = -(i*(d+1)+j)
                row[f] = eps*(-1)**pos
                wanted[(f,)+tuple(x for x in T if x!=j)] = 1
            rows.append(row)
        for key, value in expand(rows).items():
            ans[key] += value*eps
    assert ans == wanted and len(wanted)==comb(d,2)
    assert min(r + comb(d-max(0,r-1),2) for r in range(d+1)) == d

for d in range(3, 25):
    check(d)
    for n in range(2,d+1):
        D = comb(d,n-1)
        for s in range(d+1):
            # h is the number of deficient terms. Test its least possible value.
            h = max(0, D-comb(s,n-1))
            assert s+(n-1)*h >= d
print('214 exact expansion and hyperplane bound for d=3..24 passed')
for d,n in [(4,3),(8,7),(10,3),(16,4),(24,6)]:
    print('214 m, n, uniform lower bound',d+1,n,(comb(d,n-1)+d+n-1)//n)
