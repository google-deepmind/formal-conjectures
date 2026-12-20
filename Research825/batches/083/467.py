"""ID 467, rational exclusion for pi^e. All bounds in units of 10^-260."""
from fractions import Fraction as F
from math import ceil, factorial, floor

Q = 10**260
N = 280
e = sum(F(1, factorial(k)) for k in range(N+1))
el, eu = floor(e*Q), ceil(Q*(e+F(1,N*factorial(N))))

def atan(d):
    x = sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(N))
    return x, x+F(1,(2*N+1)*d**(2*N+1))

a,b = atan(5)
c,d = atan(239)
pl,pu = floor(Q*(16*a-4*d)), ceil(Q*(16*b-4*c))
assert 3*Q < pl < pu < 4*Q

def up(x,y):
    return -((-x)//y)

def log_ratio(lo,hi,base):
    # log(x/base) = 2 atanh((x-base)/(x+base))
    a = Q*(lo-base)//(lo+base)
    b = up(Q*(hi-base),hi+base)
    assert 0 < a <= b < Q//2
    l,u = a,b
    s,t = 0,0
    for j in range(330):
        s += 2*l//(2*j+1)
        t += up(2*u,2*j+1)
        l = (l*a*a)//(Q*Q)
        u = up(u*b*b,Q*Q)
    return s,t+up(8*u,3*661)

ll,lu = log_ratio(pl,pu,2*Q)
ml,mu = log_ratio(2*Q,2*Q,Q)
x,y = el*(ll+ml)//Q,up(eu*(lu+mu),Q)
assert 3*Q < x <= y < 4*Q
l=u=s=t=Q
for k in range(1,301):
    l = (l*x)//(k*Q)
    u = up(u*y,k*Q)
    s += l
    t += u
# Terms after order 300 have successive ratios bounded by 4/301.
t += up(4*u,297)
assert 22*Q < s < t < 23*Q and t-s < 10**12
for digits in (6,110):
    A,B,C,D = 22,1,23,1
    while B+D <= 10**digits:
        p,q = A+C,B+D
        if p*Q < q*s:
            A,B = p,q
        elif p*Q > q*t:
            C,D = p,q
        else:
            raise ArithmeticError("interval too wide")
    assert B*C-A*D==1 and A*Q<B*s and D*t<C*Q
    assert max(B,D) <= 10**digits < B+D
    print("467", digits,A,B,C,D)
