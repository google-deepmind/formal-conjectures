"""ID 117. Rational checks of Fourier tails and dilation small divisors."""
from fractions import Fraction as F
from math import factorial
# pi > 3.14 via Machin's identity, alternating series
assert 16*(F(1,5)-F(1,3*5**3))-4*F(1,239)>F(314,100)
def exp_bounds(x):
    assert 0 < x <= 14
    s=sum(x**j/factorial(j) for j in range(60))
    return s,s+x**60/factorial(60)/(1-x/61)
assert exp_bounds(F(69,100))[1]<2<exp_bounds(F(70,100))[0]
assert F(314,100)**2/F(7,10)>14
assert exp_bounds(F(14))[0]>10**6
# delta>.08 since 1+log(log 2)<.92 log 2, test at .70 by monotonicity
assert exp_bounds(1-F(92,100)*F(70,100))[1]*F(70,100)<1
q=F(1,10**6)
D=2*7*72*q/(1-q)**2
assert D<F(2,1000)
assert D/F(69,100)<F(3,1000)
assert 288/(1-q)+6<300
for m in range(1,201):
    a=3**m
    for b in (1<<(a.bit_length()-1),1<<a.bit_length()):
        assert a!=b and max(a,b)<=2*a
        assert F(abs(a-b),max(a,b))>=F(1,2*a)
for j in range(1,100):
    assert F(3,10**6)**j<F(1,10**5)**j
print("117 derivative bound",D,"small divisors checked",200,"tail scales",99)
