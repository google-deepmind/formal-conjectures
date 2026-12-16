"""ID 287. Rational enclosures for the proposed Euler factors. Python 3.9+."""
from fractions import Fraction as F
from math import isqrt, comb, factorial, lcm, prod

X, L, N, D = 8192, 16, 280, 10**80
primes = [p for p in range(2,X+1) if all(p%q for q in range(2,isqrt(p)+1) if q<p)]
assert len(primes)==1028

def pair(a,b=1):
    return D*a//b, -(-D*a//b)
def mul(x,y):
    return x[0]*y[0]//D, -(-x[1]*y[1]//D)
def power(x,n):
    if n<0:
        assert x[0]>0
        return power((D*D//x[1],-(-D*D//x[0])),-n)
    z=pair(1)
    while n:
        if n&1:
            z=mul(z,x)
        x=mul(x,x)
        n//=2
    return z

def tail_zeta(s):
    # Euler transform of eta(s). Integer differences use a common denominator.
    h=lcm(*range(1,N+1))**s
    row=[h//i**s for i in range(1,N+1)]
    a=0
    for _ in range(N):
        assert 0<=row[0]<=h
        a=2*a+row[0]
        row=[x-y for x,y in zip(row,row[1:])]
    b=2**(s-1)
    den=(b-1)*h*2**N
    z=pair(a*b,den)[0], pair((a+h)*b,den)[1]
    for p in primes:
        z=mul(z,pair(p**s-1,p**s))
    return z

tails={s:tail_zeta(s) for s in range(2,L+1)}

def certificate(k):
    d=k-1
    # (1-x)^(d*d) sum_j binom(d,j)^2 x^j
    a=[sum((-1)**(n-j)*comb(d*d,n-j)*comb(d,j)**2
           for j in range(min(n,d)+1)) for n in range(L+1)]
    assert a[:3]==[1,0,-comb(k,2)**2]
    for n in range(L+1):
        assert a[n]==sum((-1)**(n-j)*comb(k*k,n-j)*comb(d+j,j)**2
                         for j in range(n+1))
    # g_n = [x^n] x A'(x)/A(x)
    g=[0]
    e={}
    for n in range(1,L+1):
        g.append(n*a[n]-sum(a[i]*g[n-i] for i in range(1,n)))
        v=-g[n]-sum(j*ej for j,ej in e.items() if n%j==0)
        assert v%n==0
        e[n]=v//n
    z=pair(1)
    for p in primes:
        b=sum(comb(d,j)**2*p**(d-j) for j in range(d+1))
        z=mul(z,pair((p-1)**(d*d)*b,p**(d*d+d)))
    for n in range(2,L+1):
        z=mul(z,power(tails[n],-e[n]))
    M=4*d*d
    err=F(M**(L+1),L*X**L)*(1+sum(F(abs(e[n]),M**n-1) for n in e))
    assert 0 <= err < 1
    correction=pair(err.denominator-err.numerator,err.denominator)
    low=mul(z,correction)[0]
    high=mul(z,power(correction,-1))[1]
    assert 0<low<=high<D
    assert (high-low)*10**24<low
    return low,high

for k in range(1,7):
    f=prod(F(factorial(j),factorial(j+k)) for j in range(k))
    G=f*factorial(k*k)
    assert G.denominator==1
    if k<=4:
        assert G==[0,1,2,42,24024][k]
    if k>1:
        lo,hi=certificate(k)
        assert hi<prev
        print("287 k, G, a_k endpoints / 10^40",k,G,lo//10**40,-(-hi//10**40))
    else:
        lo=D
    prev=lo
