"""ID 337. Exact normalized kernel moments and strict-boundary tests."""
from fractions import Fraction as F
from math import comb,prod,factorial

checks=0
for n in range(4,17):
    for d in range(1,9):
        # Angular coordinate moment on the unit sphere times radial beta ratio.
        def moment(j):
            return sum(F((-1)**i*comb(d,i),n+2*j+2*i) for i in range(d+1))
        m=moment(0)
        for j in range(17):
            sphere=prod(F(1+2*i,n+2*i) for i in range(j))
            exact=moment(j)*sphere/m
            bessel=F(factorial(2*j),4**j*factorial(j))/prod(F(n,2)+d+i+1 for i in range(j))
            assert exact==bessel
            checks+=1
print("337 moments",checks)
for n in (4,6,8,10):
    p=F(4,3)
    c=n*(1/p-F(1,2))-F(1,2)
    assert c>0
    for gap in (F(0),F(1,16),F(1,1024)):
        exponent=n-1-p*(F(n+1,2)+c+gap)
        assert exponent==-1-p*gap
        print("337 n, p, critical, gap, radial exponent",n,p,c,gap,exponent)
assert 0**0==1  # explains why a max-power formula cannot replace a strict cutoff at zero
