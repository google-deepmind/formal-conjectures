"""ID 286. Exact Ehrhart calculation for the diagonal term."""
from functools import lru_cache
from itertools import product
from math import comb, factorial
from fractions import Fraction


def count(n):
    @lru_cache(None)
    def fill(rows, caps):
        if not rows:
            return 1
        return sum(fill(rows-1, tuple(sorted(c-x for c,x in zip(caps,row))))
                   for row in product(*(range(c+1) for c in caps)) if sum(row)<=n)
    return fill(4,(n,)*4)


samples=[count(n) for n in range(8)]
values=[samples[-n-5] if n<=-5 else 0 if n<0 else samples[n] for n in range(-11,8)]
assert len(values)==19
for _ in range(16):
    values=[y-x for x,y in zip(values,values[1:])]
assert len(set(values))==1
V=values[0]
g=Fraction(factorial(16))
for i in range(4):
    g*=Fraction(factorial(i),factorial(i+4))
assert g==24024 and V>g
print('286 lattice counts',samples)
print('286 normalized diagonal, total target, required off-diagonal',V,int(g),int(g)-V)
# Exponents for the outer shell using fourth and twelfth moments.
b=Fraction(5,4)
assert b/2-1+Fraction(3,8)==0
assert Fraction(5*4+3*17,8) < 15
print('286 shell leading coefficient in units a4 / 16!',-V*(b**16-1))
