"""Finite tests of cyclic blocks and the final two error budgets. Standard Python."""
from fractions import Fraction as F
from itertools import product

pairs = zeros = 0
for d in range(2, 6):
    points = [x for x in product((-1,0,1), repeat=d) if any(x)]
    for x in points:
        k = next(i for i,c in enumerate(x) if c)
        orbit = [(0,)*j + x[:d-j] for j in range(d)]
        for y in points:
            moments = [sum(a*b for a,b in zip(w,y)) for w in orbit]
            h = max(i for i,c in enumerate(y) if c)
            assert (not any(moments)) == (h < k)
            if h >= k:
                assert moments[h-k] == x[k]*y[h]
            else:
                zeros += 1
            pairs += 1
print("461 nonzero ordered pairs, annihilating pairs",pairs,zeros)

# Enumerate possible failure counts for two separate average-square bounds.
states = 0
for level in range(9):
    m = 2**level
    # r failures at distance >=1/4 require r/16 <= m/64.
    for a,b in product(range(m//4+1),repeat=2):
        assert F(m-a-b,m) >= F(1,2)
        states += 1
    if m>=4:
        assert F(m//4,16*m) == F(1,64)
        assert m-2*(m//4)==m//2
assert (F(7,8)-F(1,2))**2 > 2*F(1,4)**2
# Worst-case residual mu/4, after splitting and perturbation.
for j in range(1,65):
    mu=F(1,2**j)
    delta=mu/8
    assert mu/4-delta>0 and mu/4-2*delta==0
    assert mu/4-2*(delta/2)>0
print("461 count pairs, dyadic endpoint checks",states,64)
