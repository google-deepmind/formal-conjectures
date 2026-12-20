"""ID 508. Rational upper bounds using only elementary inequalities."""
from fractions import Fraction as Q
def log2range(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    return 2*sum(z**(2*k+1)/(2*k+1) for k in range(10))+2*z**21/(21*(1-z*z))
def upper(x):
    assert x>=1
    i=0
    while x>2:
        i+=1
        x/=2
    v=log2range(x)+i*log2range(Q(2))
    return Q(1+v.numerator*10**10//v.denominator,10**10)
for d in [64,1000,2048,10000,10**6,10**9,10**12]:
    h=Q(1,d-1)
    t=2*h*upper(Q(6*d))
    assert 0<t<1
    B=max(Q(2,d),(6*upper(Q(d))+2*upper(Q(2)))*h+Q(8,d*d),t/(1-t))
    value=2*h/(1-2*h*upper(Q(2)))*upper(Q(11,5)*3*d*B)
    print('508 d, upper trillionths of pi',d,1+value*10**12//1)
