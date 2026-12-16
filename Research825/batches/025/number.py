"""ID 163. Exact certificates for the four modular forms. No numerical L-values."""
from fractions import Fraction as F
from math import comb, factorial

def coeffs(d,N):
    a=[0,1]
    prime={}
    for n in range(2,N+1):
        p=next(i for i in range(2,n+1) if n%i==0)
        if 2*d%p==0:
            a.append(0)
            continue
        if p not in prime:
            squares={x*x%p for x in range(p)}
            prime[p]=-sum((1 if y in squares else -1) for x in range(p)
                          if (y:=(x*x*x-d*d*x)%p))
        a.append(prime[p]*a[n//p]-(p*a[n//p//p] if n%(p*p)==0 else 0))
    assert all(v==0 for n,v in enumerate(a) if n%4!=1)
    return a

def bernstein(P,u):
    n=len(P)-1
    # Power basis at u*t to degree-n Bernstein basis on 0 <= t <= 1.
    v=[c*u**i/comb(n,i) for i,c in enumerate(P)]
    return [sum(comb(j,i)*v[i] for i in range(j+1)) for j in range(n+1)]

for d,b in [(1,35),(3,71),(5,81),(15,93)]:
    N=140
    a=coeffs(d,4*N+1)
    B=[a[4*i+1] for i in range(N+1)]
    u=F(b,100)**4
    derivative=d>3
    P=[-i*B[i] for i in range(1,len(B))] if derivative else B
    z=next(i for i,c in enumerate(P) if c)
    # pi > 3.14, sqrt(32) < 5.66.
    x=F(628,566*d)
    assert sum(x**j/factorial(j) for j in range(10)) > F(100,b)
    lo=min(bernstein(P[z:],u))
    assert lo>F(9,10)
    i=N+1
    rho=u*F(i+1,i)**3
    assert rho<1
    err=i*(4*i+1)**2*u**(i-3)/(1-rho)
    assert err<F(1,10**6)
    print("163 d, derivative, initial zeros, scaled floor / 1000, tail < 10^-6",
          d,derivative,z,int(1000*lo))
