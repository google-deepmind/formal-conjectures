from math import factorial, comb
from fractions import Fraction as Q
from itertools import combinations
# Product interpolation in the falling-factorial basis.
for d in range(1,9):
    N=(d+1)**2
    determinant=1
    for i in range(d+1):
        for j in range(d+1):
            determinant*=factorial(i)*factorial(j)
            assert all(comb(a,i)*comb(b,j)==0 for a in range(d+1) for b in range(d+1) if (a,b)<(i,j))
    assert determinant==__import__('math').prod(factorial(i) for i in range(d+1))**(2*(d+1))
    print(d,N,determinant)
def point(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))
# Half-angle with rational sine and cosine.
circle=[(a*a-b*b,2*a*b) for a,b in map(point,map(Q,range(1,34)))]
assert len(set(circle))==33
for (x,y),(u,v) in combinations(circle,2):
    from math import isqrt
    r=(x-u)**2+(y-v)**2
    assert isqrt(r.numerator)**2==r.numerator and isqrt(r.denominator)**2==r.denominator
print('rational distances on circle:',comb(len(circle),2))
