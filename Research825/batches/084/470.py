"""Dyadic LCM tests for Euler's constant, exact rational arithmetic."""
from math import lcm, factorial
from fractions import Fraction as F


def bernoulli(n):
    # B_0 and the even Bernoulli numbers from the standard binomial recurrence.
    B = [F(1)]
    for m in range(1,n+1):
        s = F(1-2*m,2)
        c = 1
        for j in range(1,m):
            c = c*(2*m+3-2*j)*(2*m+2-2*j)//((2*j-1)*(2*j))
            s += c*B[j]
        B.append(-s/(2*m+1))
    return B


def center(n):
    H = sum(F(1,k) for k in range(1,n+1))
    log2lo = 2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(2*n))
    m = n.bit_length()-1
    assert 2**m == n
    x = H-m*log2lo-F(1,2*n)+sum(B[k]/(2*k*n**(2*k)) for k in range(1,n))
    eps = F(4*factorial(2*n),2*n*(6*n)**(2*n)) + F(3*m,4*(4*n+1)*81**n)
    return x,eps


B = bernoulli(512)
assert B[:5] == [1,F(1,6),-F(1,30),F(1,42),-F(1,30)]
for m in range(1,10):
    n = 2**m
    x,eps = center(n)
    D = lcm(*range(1,n+1))
    E = lcm(*range(1,2*n+1))
    J = E//D
    assert 1<J<=4**n and E==J*D and E<=16**n
    dist = abs(D*x-round(D*x))
    assert J*(dist-D*eps) > F(1,2)
    if n == 2:
        assert J*(dist+D*eps) < 1
    print("470",n,"floor of 10^6 * distance",int(10**6*dist),"jump bits",J.bit_length())

# Independent exclusion of arbitrary small denominators using one interval.
limit = 10**400
p = x.limit_denominator(limit)
# Fraction.limit_denominator returns a closest rational. Verify via unimodular neighbors.
a,b=p.numerator,p.denominator
d=pow(a,-1,b)
f=b-d
d+=(limit-d)//b*b
f+=(limit-f)//b*b
c,g=(a*d-1)//b,(a*f+1)//b
assert a*d-b*c == g*b-a*f == 1
assert 0<d<=limit<d+b and 0<f<=limit<f+b
assert F(c,d)<x-eps<x+eps<F(g,f)
assert abs(x-p)>eps
print("470 denominators excluded through 10^400")
