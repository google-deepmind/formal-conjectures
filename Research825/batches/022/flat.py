"""114. Two-sided full-circle certificates using integer Bernstein subdivision."""
from itertools import product
from math import comb, factorial

def inside(a,n):
    # x=cos(2*pi*theta)=2t-1. Coefficients in Bernstein basis times 4*(n-1)!.
    m=n-1
    f=factorial(m)
    coeff=[4*n*f]*n
    for j in range(1,n):
        c=sum(u*v for u,v in zip(a,a[j:]))
        if c:
            for k in range(n):
                b=sum((-1)**(j-i)*comb(2*j,2*i)*comb(m-j,k-i)
                      for i in range(max(0,k-m+j),min(j,k)+1))
                coeff[k]+=8*c*(f//comb(m,k))*b
    assert coeff[0]==4*f*sum((-1)**i*v for i,v in enumerate(a))**2
    assert coeff[-1]==4*f*sum(a)**2
    return test(coeff,n*f,9*n*f,8)

def test(row,lo,hi,depth):
    if min(row)>=lo and max(row)<=hi:
        return True
    if not depth or not (lo<=row[0]<=hi and lo<=row[-1]<=hi):
        return False
    m=len(row)-1
    left,right=[],[]
    for i in range(m+1):
        left.append(row[0]<<(m-i))
        right.append(row[-1]<<(m-i))
        row=[u+v for u,v in zip(row,row[1:])]
    return (test(left,lo<<m,hi<<m,depth-1) and
            test(right[::-1],lo<<m,hi<<m,depth-1))

for n in range(3,15):
    good=[]
    for tail in product((-1,1), repeat=n-1):
        a=(1,)+tail
        if all(n<=4*sum(v*(-1)**(j*k) for k,v in enumerate(a))**2<=9*n
               for j in (0,1)) and inside(a,n):
            good.append(a)
    codes={tuple(a[i]*a[i+1] for i in range(0,n-1,2)) for a in good}
    print('114 n, certified with first sign +, pair codes',n,len(good),len(codes))
