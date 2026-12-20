"""Dyadic enclosures for prescribed-period centers. Only integer arithmetic."""
from math import isqrt
def enclosure(n,m):
    D=1<<(2*n+32)
    x=2*D-m*D//4**(n-1)
    lo=hi=0
    for _ in range(n-2):
        lo=isqrt((lo+x)*D)
        hi=isqrt((hi+x)*D)+1
    return (x*x-x*D-hi*D,x*x-x*D-lo*D)
for n in range(3,501):
    assert enclosure(n,1)[0]>0
    assert enclosure(n,10)[1]<0
print("505 opposite signs for 498 dyadic brackets, periods 3 to 500")
# Count distinct prime-period real centers for small periods using Sturm.
from sympy import Poly, symbols, QQ
c=symbols('c')
z=Poly(0,c,domain=QQ)
for n in range(1,8):
    z=z*z+Poly(c,c,domain=QQ)
    if n in [2,3,5,7]:
        g=z.exquo(Poly(c,c,domain=QQ))
        assert g.eval(0)!=0 and g.gcd(g.diff()).degree()==0
        print("505 exact period",n,"degree",g.degree(),"real",g.count_roots(-2,1))
