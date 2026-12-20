"""Gu v1 parameter audit. Run with python3 without -O. No graph enumeration."""
from fractions import Fraction as F

y = 50000
n = 101000*y
m = 401*y
a, b = F(492,1000), F(635,1000)
c1, c2 = 36*y//100, 64*y//100 - 21
r = n+y-20
assert all(v.denominator == 1 for v in [a*n, b*y, F(36,100)*y, F(64,100)*y])
# Lemma 5.1. All local miss probabilities and both coefficient estimates.
for d in range(1,6):
    assert (F(63,100))**d >= F(1,2)-F(875,10000)*d
    assert 1-F(35,101-d) >= F(63,100)
assert F(35,100)*y+235 <= c1
assert F(35,100)*(2*F(299,100)-3) >= F(1043,1000)
assert F(399,100)*F(175,1000) <= F(7,10)
assert F(43,1000)*(c1-200)-740 > 0
# Lemma 5.2. Affine slack lower bounds at the endpoints / minimum K.
t = F(7,5)
margins = [(3*b-1)*n/10, (3*a-t)*n,
           ((4*b-F(1,2))*a-1)*t*n, (4*b*(t-1+a)-a-t)*n]
assert min(margins) > 3*y
# Section 6. Coverage, union caps, small X,V,Y, truncation and row selection.
assert 2+3+2 <= r-1 and 2+1 <= n-10 and c1 >= 1
assert n-10+2*c1 <= r-1 and F(n,2)+3*y <= r-1
assert max(n+2*c1,n-21+y,n+c1+c2,(n-10)+(y-10)-1) <= r-1
assert b*y <= c2 and 3*c2 >= y and 3*b+1 < 3
assert 4*a*b > 1 and 2*b > 1
A = a*n+2*m+1
assert 2*A <= n-21 and A+3*b*y+4*y <= r-1
assert F(n,10) < a*n and c1+10 <= y and m-y > 2*y
assert 4*(1-F(y,m-1)) >= F(399,100)
# Bound N using exponents alone.
L = 4*n+2*y+100
D = 2*L
E = 2*n+y
assert 2+3*n+L*(2*n+n*y) < 2**100 and E > 100 and D+1 < 2**36
assert 2+2*(E+36) < L-1 and 8*r < 2**100
print('y,n,L,D',y,n,L,D)
print('lemma 5.2 minimum margin above 3y',min(margins)-3*y)
print('N < 2^',E+36)
