"""ID 341. Exact rational functions of x=r^(2m) for moments -2k."""
from math import comb
from fractions import Fraction as Q

def numerator(k):
    d=2*k-1
    return [sum((-1)**i*comb(d,i)*comb(n-i+k-1,k-1)**2 for i in range(n+1))
            for n in range(d)]

trials=0
for k in range(1,33):
    co=numerator(k)
    assert co==[comb(k-1,n)**2 for n in range(k)]+[0]*(k-1)
    assert sum(co)==comb(2*k-2,k-1)
    for m in (1,2,3,7):
        r=Q(7,8)
        x=r**(2*m)
        H=sum(c*x**n for n,c in enumerate(co))/(1-x)**(2*k-1)
        if k==1:
            assert H==1/(1-x)
        assert 1 <= H*(1-x)**(2*k-1) <= sum(co)
        trials+=1
print('341 exact numerator certificates, rational evaluations',32,trials)
print('341 numerator at k=8',numerator(8)[:8])
