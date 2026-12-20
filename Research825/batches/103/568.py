"""ID 568. Rational eta approximations, forced denominators and integral bounds."""
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod

def B(a,b):
    return F(factorial(a-1)*factorial(b-1),factorial(a+b-1))
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def check(n, weights):
    r=len(weights)-1
    D=n+r
    L=sum(w*2**j for j,w in enumerate(weights))
    H=[F(0)]
    for k in range(1,D+1):
        H.append(H[-1]+F((-1)**(k-1),k**9))
    A=F(0)
    lo=F(0)
    hi=F(0)
    for j,w in enumerate(weights):
        if not w: continue
        A+=w*sum(comb(j,t)*H[n+t] for t in range(j+1))
        lo+=w*B(n+1,j+9)
        hi+=w*B(n-7,j+9)
    R=A/L
    q=R.denominator
    ps=[p for p in range(D//2+1,n+1) if prime(p) and L%p]
    M=prod(ps)
    assert q%M**9==0 and all(q%p**10 for p in ps)
    lo/=2*factorial(8)*L
    hi/=factorial(8)*L
    assert 0<lo<hi
    assert lo>=B(n+1,r+9)/(2*factorial(8)*2**r)
    assert F(1,2)<R<1
    print(568,n,r,len(ps),q.bit_length(),(M**9*lo).__floor__().bit_length(),
          (q*lo).__floor__().bit_length(),(q*hi).__floor__().bit_length())
for n in (25,50,100,200,400,800):
    r=16*n//25
    check(n,[0]*r+[1])
    check(n,[0]*(r-1)+[2,1])
