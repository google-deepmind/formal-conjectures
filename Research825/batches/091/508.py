"""Upper bounds in millionths of pi. No transcendental evaluations."""
from fractions import Fraction as F
def radius(d,e):
    D=2**32
    a,b=0,D
    while b-a>1:
        m=(a+b)//2
        if d**e*m**(d-1)<=D**(d-1):a=m
        else:b=m
    assert a**(d-1)*d**e<=D**(d-1)<b**(d-1)*d**e
    return F(a,D)
for d in [3,4,5,8,12,16,32,64,100,256,512,1000,2048]:
    alpha=F(1,d-1)
    first=(1+F(1,d))*radius(d,1)**2
    s=radius(d,3)*(1-F(4,d*d))
    second=0
    for k in range(1,65):
        coeff=alpha/k
        for j in range(1,k):coeff*=1+(k-1)*alpha/j
        assert coeff>=alpha/k
        second+=(d-1)*k*coeff**2*s**(2*k)
    assert 0<second<1-first
    print("508",d,"upper millionths of pi",10**6-((first+second)*10**6//1))
