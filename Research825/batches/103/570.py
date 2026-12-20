"""Exact bounds for the reciprocal correction, independent of any independence claim."""
from fractions import Fraction as F
def approx(s):
    return 2**s-F(4,3)**s-1-F(4,5)**s+F(8,9)**s+F(2,3)**s
def interval(s,N):
    lo=sum(F(1,j**s) for j in range(2,N+1))
    hi=lo+F(1,(s-1)*N**(s-1))
    return 1/hi,1/lo
assert F(111,100)**5*F(16,27)<1
for s in range(15,502,2):
    a=approx(s)
    r=F(16,27)**s
    # Keep the first omitted negative term visible.
    l,h=interval(s,12)
    assert a-2*r<l<h<a
    if s>=101:assert h<a-r/2
    # A hypothetical numerator excess k determines an integral denominator.
    for k in range(1,101):
        assert (k*l).__floor__()==(k*h).__floor__()
print(570,'244 odd exponents, 24400 exclusions for numerator excesses 1..100')
