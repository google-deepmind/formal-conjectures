"""Finite stress tests of the numerical part of 602. No geometric assumptions tested."""
from itertools import product
from fractions import Fraction as F

for n in [3,5,7,11,13,17,19,23]:
    d=n**5
    h=5*d//n**2
    K2=5*d*(n-2)**2//n**2
    c2=2*d-10*(d//n)+15*(d//n**2)
    assert (K2+c2)%12==0
    assert K2-2*c2==n**3*(n*n-10)
    if n in [5,7]:
        print(602,n,h,K2-2*c2,K2-2*c2-6*h,K2-2*c2-3*h)
# Test even nonmonotone layer ranks and a minimal Chern character.
checks=0
for N in range(1,7):
    for ranks in product(range(N+1),repeat=5):
        c=sum(ranks)
        u=sum((2*j+1)*r for j,r in enumerate(ranks))
        for b in range(8):
            c0=c-b*N
            u0=u-2*b*c+b*b*N
            assert u0>=c0
            assert u0-c0==u-(2*b+1)*c+b*(b+1)*N
            checks+=1
print(602,'layer tests',checks)
checks=0
for den in range(1,10):
    for a,b,c in product(range(den),repeat=3):
        m=[F(x,den) for x in (a,b,c)]
        mean=sum(m)/3
        var=sum((x-mean)**2 for x in m)/3
        slack=mean*(1-mean)-var
        assert slack==sum(x*(1-x) for x in m)/3
        assert slack>=0 and (slack==0)==(a==b==c==0)
        checks+=1
print(602,'window tests',checks)
