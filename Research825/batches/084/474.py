"""ID 474. Exact checks for the segment change and the summability step."""
from fractions import Fraction as Q
from itertools import product

pairs = 0
for n in range(1,9):
    for v in product(range(-1,2), repeat=n):
        if not any(v):
            continue
        # The affine identity works before normalizing the direction.
        a = tuple(3*i-7 for i in range(n))
        for k in range(-4,5):
            # Cross multiply the two formulas by eight.
            assert all((4-k)*b+(4+k)*(b+w) == 8*b+4*w+k*w for b,w in zip(a,v))
            pairs += 1
print("474 exact affine comparisons", pairs)

# s=n-1, epsilon=1/(2n). Choose scales j=2*n*(n-1)*k.
for n in range(2,9):
    D = 2**(4*(n-1))
    v = [D//(2**((n-1)*k)) for k in range(5)]
    norm = sum(2**(n*(4-k)) for k in range(5))
    wins = seen = 0
    for A in product((0,1,2,4,8,16), repeat=5):
        if not any(A):
            continue
        lhs = sum(x*y for x,y in zip(A,v))**n
        rhs = norm**(n-1)*sum(x**n for x in A)
        assert lhs <= rhs
        if lhs == rhs:
            assert A == (16,8,4,2,1)
            wins += 1
        seen += 1
    assert wins == 1
    print("474 n",n,"nonzero cost profiles",seen,"equality",wins)
