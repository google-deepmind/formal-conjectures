"""ID 469. Smallest denominator meeting a rational enclosure of log pi."""
from fractions import Fraction as F

D = 10**270

def atan_bounds(d, n):
    assert n % 2 == 0
    a = sum(F((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(n))
    return a, a + F(1, (2*n+1)*d**(2*n+1))

def atanh_bounds(x, n):
    # Floor each term on a common grid. The upper endpoint also covers the tail.
    assert 0 < x <= F(1,3)
    p, q = x.numerator, x.denominator
    u, v, s = p, q, 0
    for i in range(n):
        s += (D*u)//((2*i+1)*v)
        u *= p*p
        v *= q*q
    tail = F(u*q*q, (2*n+1)*v*(q*q-p*p))
    assert tail < F(1,D)
    return F(s,D), F(s+n+1,D)

a,b = atan_bounds(5,200)
c,d = atan_bounds(239,60)
pl,ph = 16*a-4*d, 16*b-4*c
assert 3 < pl < ph < 4
z = lambda t: (4-t)/(4+t)
zl, zh = z(ph), z(pl)
x = F(int(zl*D),D)
y = F(1+int(zh*D),D)
assert 0 < x <= zl < zh < y < F(1,7)
u,v = atanh_bounds(F(1,3),290)
lo = 4*u-2*atanh_bounds(y,165)[1]
hi = 4*v-2*atanh_bounds(x,165)[0]
assert 1 < lo < hi < 2 and hi-lo < F(1,10**266)
a,b,c,d = 1,1,2,1
while True:
    p,q = a+c,b+d
    if F(p,q)<lo: a,b=p,q
    elif F(p,q)>hi: c,d=p,q
    else: break
assert b*c-a*d == 1 and F(a,b)<lo<=F(p,q)<=hi<F(c,d)
assert q == b+d and q > 10**130
print("469 width < 10^-266, least denominator in enclosure", q)
print("469 enclosing parents", a,b,c,d)
