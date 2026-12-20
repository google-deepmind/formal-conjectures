"""ID 468. Directed fixed-point enclosures. No floating point."""
from fractions import Fraction as F
from math import floor, ceil

Q = 10**300

def atan(d):
    # Partial sum ending with the negative term.
    n = 240
    x = sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n))
    return x, x + F(1, (2*n+1)*d**(2*n+1))

a,b = atan(5)
c,d = atan(239)
L,U = floor(Q*(16*a-4*d)), ceil(Q*(16*b-4*c))
assert 3*Q < L < U < 4*Q

def up(x, y):
    return -(-x//y)

# z = (pi-1)/(pi+1). log(pi) = 2 atanh(z).
l,h = Q*(L-Q)//(L+Q), up(Q*(U-Q), U+Q)
assert 0 < l < h and 5*h < 3*Q
lo,hi = l,h
A=B=0
for j in range(700):
    A += 2*lo//(2*j+1)
    B += up(2*hi,2*j+1)
    lo,hi = lo*l*l//(Q*Q), up(hi*h*h,Q*Q)
B += up(4*hi,1401)  # 2/(1-z²) < 4
x,y = L*A//Q,up(U*B,Q)
assert 3*Q < x < y < 4*Q

# exp(pi log(pi)). The ratio after term 250 is below 1/2.
s=t=u=v=Q
for k in range(1,251):
    u,v=u*x//(Q*k),up(v*y,Q*k)
    s+=u
    t+=v
t+=v
assert 36*Q < s < t < 37*Q and t-s<10**8
limit=10**140
a,b,c,d=36,1,37,1
while b+d<=limit:
    p,q=a+c,b+d
    if p*Q < q*s:
        a,b=p,q
    else:
        assert p*Q>q*t
        c,d=p,q
assert b*c-a*d==1 and max(b,d)<=limit<b+d
assert a*Q < b*s and d*t < c*Q
print("468 width in units of 10^-300", t-s)
print("468 left",a,b)
print("468 right",c,d)
