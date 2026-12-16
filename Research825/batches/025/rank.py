from math import isqrt
def trace(p):
    if p==2:
        return p-sum((y*y+y-x**3-x*x+2*x)%p==0 for x in range(p) for y in range(p))
    return -sum((lambda t: -1 if t==p-1 else t)(pow((4*(x**3+x*x-2*x)+1)%p,(p-1)//2,p)) for x in range(p))
a=[0,1]
for n in range(2,161):
    p=next((p for p in range(2,isqrt(n)+1) if n%p==0),n)
    a.append(trace(n) if p==n else a[p]*a[n//p]-(p*a[n//p//p] if n%(p*p)==0 else 0))

from fractions import Fraction as F
from math import comb
# Certified derivative of sum a_n q^(n-1), on [0,3/4].
B=F(3,4)
coef=[(n-1)*a[n]*B**(n-2) for n in range(2,len(a))]
d=len(coef)-1
control=[sum(coef[i]*F(comb(j,i),comb(d,i)) for i in range(j+1)) for j in range(d+1)]
assert max(control)<-1
assert B*F(162,161)**3 < F(4,5)
tail=5*161**3*B**159
assert tail<F(1,1000)
print('165 Bernstein peak',max(control),'tail below 1/1000')
assert 1+F(3,10)+F(9,200)>F(4,3)
assert 48+512-27-144==389 and all(389%i for i in range(2,20))
assert pow(856,194,389)==1 and trace(389)==1
def g(x): return x**3+2*x*x-8*x+2
assert 4*64+4*512-64-108-576==4*389
assert 4*4*389 < 9**4
assert g(1)==-3
for p,expected in [(2,[0]),(3,[1]),(5,[]),(7,[]),(11,[4,6,10])]:
    roots=[x for x in range(p) if g(x)%p==0]
    assert roots==expected
patterns=[[pow(4*x-2*t,5,11) for t in roots] for x in (0,1)]
assert patterns==[[1,10,10],[10,1,10]]
print('165 Legendre symbols at 11 (10 means -1)',patterns)
