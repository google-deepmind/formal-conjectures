"""292. Rational checks of the triple argument and multiplicity pitfalls."""
from fractions import Fraction as F
from itertools import product

assert F(73,96) / F(11,12) < F(5,6)
assert F(1,3) + F(4,3) + F(41,60) < F(20,8)
assert 6 * F(22,7) < 19
assert F(1,2*20*19**2) > F(1,16000) > F(1,20000)
assert F(2,9) - F(1,6) > F(1,20)
delta = F(1,10**12)
assert F(1,200000) == 2*F(1,20)*F(1,20000)
assert 2*delta < (F(1,200000) - delta/2)**2

# Polynomial identity check by interpolation. Each variable has degree at
# most 3. c,d represent cos x,cos y and u,v represent F(x),F(y).
for x,y,c,d,u,v,h in product(range(4), repeat=7):
    z=x+y
    X,Y=h*c+u,h*d+v
    lhs=z*(y*X*d+x*Y*c)-h*(x*y*c*d-X*Y)
    rhs=h*(x*x+x*y+y*y+h*h)*c*d+z*(y*u*d+x*v*c)+h*h*(u*d+v*c)+h*u*v
    assert lhs == rhs

# Simple on line, double on line, triple on line, pairs of multiplicity 1 or 2.
bad = 0
for s,d,t,p,r in product(range(8),repeat=5):
    n=s+2*d+3*t+2*p+4*r
    nd=s+d+t+2*p+2*r
    b=d+t+p+r
    assert n-s-2*b == t+2*r
    assert 2*nd - (3*s+4*b-n) == t+2*p+4*r
    bad += 2*nd < n+s
assert 2*10 < 12+9  # nine simple points and one triple
print("292: 16384 interpolation nodes, 32768 profiles,",bad,"failures of 2Nd >= N+Ns")
