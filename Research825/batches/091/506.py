from sympy import Poly, symbols, ZZ
c=symbols('c')
for d in range(2,12):
    P=Poly(0,c,domain=ZZ)
    N={}
    for m in range(1,61):
        N[m]=d**(m-1)-sum(v for k,v in N.items() if m%k==0)
        assert N[m]>0 and (m==1 or N[m]%(d-1)==0)
        if d**(m-1)<=96:
            P=P**d+Poly(c,c,domain=ZZ)
            assert P.degree()==d**(m-1) and P.gcd(P.diff()).degree()==0
            assert P.diff().trunc(d).as_expr()==1
    print('506 degree',d,'exact center counts through period 6',list(N.values())[:6])
