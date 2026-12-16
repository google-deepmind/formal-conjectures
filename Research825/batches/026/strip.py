"""ID 171. Rational Mellin bounds for the nine imaginary quadratic PID examples."""
from fractions import Fraction as F
from math import isqrt, factorial
from collections import Counter

def upper_exp_neg(x):
    # Numerator ceiling at 10^-12 avoids denominator growth.
    if x>=40:
        x=F(40)
    v=sum(x**j/factorial(j) for j in range(45))
    return (10**12*v.denominator+v.numerator-1)//v.numerator

def integral(x):
    e=F(upper_exp_neg(x),10**12)
    if x>=4:
        return 2*e/x
    # Change variable t=1+u/x, weight exp(-u). Step size 1/100.
    # E[1/(1+u/x)] <= 1 - sum(drop in step j)*P[u>=j/100].
    # exp(-1/100) >= 99/100 by convexity.
    scale=10**10
    p=scale
    J=scale
    for j in range(1,1001):
        p=p*99//100
        drop=100*x/((100*x+j)*(100*x+j-1))
        J-=int(p*drop)
    return e*(1+F(J,scale))/x

def bound(D):
    b=D%2
    c=(D+b)//4
    # Minkowski: it suffices to rule out prime ideals of norm a prime <= 2 sqrt(D)/pi.
    for p in (2,3,5,7,11):
        if 314**2*p*p<=40000*D:
            assert all((u*u-b*u+c)%p for u in range(p))
    x=F(isqrt(62800**2//D),10000)
    counts=Counter(a*a+b*a*v+c*v*v for a in range(-10,11) for v in range(-10,11) if a or v)
    total=sum(n*integral(x*r) for r,n in counts.items())
    # Outside: shell j>=11, 8j sites, norm >= 3j^2/4, x >= .49.
    assert x>=F(49,100)
    assert 11*F(3,4)*x>=4
    # exp(-4)<1/50, and integral <= 2 exp(-4j).
    total+=16*sumTail
    return total

z=F(1,50)
sumTail=z**11*(11-10*z)/(1-z)**2
assert sum(F(4)**j/factorial(j) for j in range(10))>50
for D in (3,4,7,8,11,19,43,67,163):
    B=bound(D)
    good=[]
    for j in range(501):
        t=F(j,100)**2
        if B*B*max((F(1,4)+t)**2,t*(1+t))<1:
            good.append(j)
    print("171 |disc|, 1e6*bound rounded up, height in hundredths",D,int(B*10**6)+1,max(good))
