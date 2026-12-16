"""ID 200. Exact shadow certificate and extended-parabola test. Python 3."""
from math import comb
from fractions import Fraction
from collections import Counter
from itertools import product


def K(i, j):
    return sum((-1)**a * comb(j, a) * 3**(i-a) * comb(12-j, i-a)
               for a in range(i+1))


A = [1] + [0]*6 + [45, 90, 70, 54, 45, 15]
for j in [0, *range(7, 13)]:
    b = 13*K(1,j) + 4*K(2,j) + K(3,j)
    s = 20*K(0,j) + 6*K(1,j) + 2*K(2,j)
    assert b + (-1)**j*s == 32*(319 if j == 0 else -1)
assert all(sum(K(i,j)*e**j*a for j,a in enumerate(A)) >= 0
           for e in [1,-1] for i in range(13))
purity = Fraction(sum(A), 4096)
assert purity == Fraction(5,64)
ball = lambda n,r: sum(comb(n,k) for k in range(r+1))
basic, pair = ball(12,3), 4*ball(10,2) + comb(10,3)
assert 7*comb(7,2) > 12*(7**2//4)
assert 6*basic + 7*pair > 4096
print('purity, dimensions, repeated mass:', purity, basic, pair, Fraction(1,12)-purity)

# Field of 25 elements with t^2 = 2.
field = list(product(range(5), repeat=2))
base = [(a,b,(a*a+2*b*b)%5,2*a*b%5) for a,b in field]


def diff(p,q):
    return tuple((a-b)%5 for a,b in zip(p,q))


def largest(points):
    counts = Counter(diff(p,q) for p in points for q in points if p!=q)
    edges = [sum(1<<j for j,q in enumerate(points) if counts[diff(p,q)] == 1)
             for p in points]

    def visit(mask,size,best):
        while mask and size + mask.bit_count() > best:
            v = mask & -mask
            mask ^= v
            best = visit(mask & edges[v.bit_length()-1], size+1, best)
        return max(size,best)
    return visit((1<<len(points))-1,0,0)


assert largest(base)==25
# Translation/shear moves the new point to first coordinate zero.
hist = Counter(largest(base+[(0,0,a,b)]) for a,b in field if a or b)
print('maximum clique across 24 representatives:', sorted(hist.items()))
assert hist == {13:12,16:12}
