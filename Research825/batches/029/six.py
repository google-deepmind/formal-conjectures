"""ID 193. Exact necessary conditions only. Run with plain Python 3."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb

for w in range(1, 11):
    profiles = []
    for s in combinations_with_replacement(range(2, min(6, w // 2)+1), 6):
        if s[0]*s[1] < w:
            continue
        if w * (1 + sum(F(6-a, a) for a in s)) > 36:
            continue
        m = 6*sum(s) - 6*w
        v = m + 2*sum(a*b-w for a,b in combinations(s,2))
        c = m//(36-w)
        if v < (2*c+1)*m - c*(c+1)*(36-w):
            continue
        profiles.append((s,m,v))
    if w < 8:
        assert not profiles
    if w == 8:
        assert profiles == [((4,)*6,96,336)]
    print("residual", w, "surviving profiles", len(profiles))

def coeff(m,j):
    return comb(8-j,m-j) if m >= j else 0

def complement(m,j):
    return 2**(2*m-8)*coeff(8-m,j)-coeff(m,j)

a5 = [complement(5,j) for j in range(5)]
a6 = [complement(6,j) + complement(6,5)*a5[j] for j in range(5)]
slack = [6*coeff(4,j) - a6[j] for j in range(1,5)]
assert slack == [266,101,22,0]
print("A5",a5,"A6",a6,"slack",slack,"mean purity factor >=",1-F(a6[0],6*70))

# Independent test on all undirected loop-free circulant qubit graph states.
# Partial trace cancels rows unless their difference has zero cut syndrome.
def normalized_purity(cut, edges):
    span = {0}
    for i in cut:
        row = sum(1 << j for j in range(8) if j not in cut and
                  edges & (1 << (min((i-j)%8, (j-i)%8)-1)))
        span |= {x ^ row for x in span}
    return F(16,len(span))

means = [sum(normalized_purity(c,e) for c in combinations(range(8),4))/70
         for e in range(16)]
assert min(means) >= F(6,5)
print("circulant minimum",min(means),"distance masks",
      [i for i,x in enumerate(means) if x == min(means)])
