"""Bracket the odd exponent cutoff by positive integer arithmetic."""
from fractions import Fraction as Q

def sign(r,d):
    # On a bracket [a,b] of the minimizer the positive term is increasing.
    def g(y):
        return r*(r*y**d-1)**d
    a,b=Q(1),Q(2)
    for _ in range(60):
        if 1+g(a)>b:
            return 1
        y=(a+b)/2
        if 1+g(y)<=y:
            return -1
        if d*d*r*r*y**(d-1)*(r*y**d-1)**(d-1)>=1:
            b=y
        else:
            a=y
    raise ArithmeticError("undecided")

for d in (3,5,7,9,11,13,15,17,19,21):
    lo,hi=Q(1),Q(2)
    for _ in range(12):
        t=(lo+hi)/2
        if sign(t,d)>0:
            hi=t
        else:
            lo=t
    assert sign(lo,d)<0 and sign(hi,d)>0
    print("504 exponent",d,"cutoff in",lo,hi)
