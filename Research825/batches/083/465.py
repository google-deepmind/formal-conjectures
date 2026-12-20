"""ID 465: rational enclosures and exact best-approximation certificates."""
from fractions import Fraction as F
from math import factorial, floor, ceil

# pi = 6 arcsin(1/2), consecutive summand ratio below 1/4.
term = F(3)
pi_lo = F(0)
for k in range(1200):
    pi_lo += term
    term *= F((2*k+1)**2, 8*(k+1)*(2*k+3))
pi_hi = pi_lo + F(4,3)*term
e_lo = sum(F(1,factorial(k)) for k in range(361))
e_hi = e_lo + F(1,360*factorial(360))

D = 10**700
lo, hi = floor(D*pi_lo*e_lo), ceil(D*pi_hi*e_hi)
assert 8*D < lo < hi < 9*D and hi-lo <= 2


def check(L,U,B):
    # Produce candidate by a library algorithm. Verify without trusting it.
    v = F(L+U,2*D).limit_denominator(B)
    a,b = v.numerator,v.denominator
    assert 1 < b <= B
    # left and right Farey neighbors in the denominator-limited sequence
    d = pow(a,-1,b)
    f = b-d
    d += (B-d)//b*b
    f += (B-f)//b*b
    c,g = (a*d-1)//b,(a*f+1)//b
    assert 0<d<=B<d+b and 0<f<=B<f+b
    assert a*d-c*b == g*b-a*f == 1
    assert c*D < L*d and U*f < g*D
    assert c*b*D+a*d*D < 2*L*b*d and 2*U*b*f < a*f*D+g*b*D
    assert b*U < a*D or a*D < b*L
    return v, F(min(abs(b*U-a*D),abs(b*L-a*D)),b*D)


v,margin = check(lo,hi,10**6)
print("465 nearest at denominator <= 10^6",v)
L = U = D
all_bounds = []
for m in range(1,33):
    L,U = L*lo//D, (U*hi+D-1)//D
    v,margin = check(L,U,10**300)
    assert margin > F(1,10**604)
    all_bounds.append(margin)
print("powers 1..32, denominators <= 10^300, min certified distance times 10^604 rounded down",
      floor(min(all_bounds)*10**604))
