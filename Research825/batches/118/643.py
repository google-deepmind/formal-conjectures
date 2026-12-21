import sys
sys.dont_write_bytecode=True
from support import *
from math import comb, factorial
def direct(n,r):
    # n! times the associated Laguerre polynomial, increasing powers
    p=[(-1)**k*comb(n+r,n-k)*(factorial(n)//factorial(k)) for k in range(n+1)]
    d=sum((-1)**k*t for k,t in enumerate(p))
    q=d-p[0]
    v=q*factorial(r)
    for k in range(1,n+1):
        q=-p[k]-q
        v+=q*factorial(k+r)
    assert q==0
    return (v if r==0 else d-v),d
def bound(N,r):
    old=(r,1)
    cur=(1+r,2+r)
    for n in range(2,N+1):
        old,cur=cur,tuple((2*n+r)*a-(n-1)*(n-1+r)*b for a,b in zip(cur,old))
        if n<=20: assert cur==direct(n,r)
    return cur
N=4096
a,b=bound(N,0)
c,d=bound(N,1)
assert c*b-a*d==factorial(N)**2
assert 0<a<b and 0<c<d
assert (c*b-a*d)*10**108<b*d
print(643,'Laguerre degree',N,'width < 10^-108')
x=enclose(Q(a,b),Q(c,d))
check(643,x)
gap(643,x,10**48)
# Independent coupled recurrences. Test the height obstruction after cancellation.
from math import gcd
A,B=(0,1),(1,1)
for k in range(1,N+1):
    A=tuple(k*x+y for x,y in zip(A,B))
    B=tuple(x+k*y for x,y in zip(A,B))
assert A==(a,b) and B==(c,d)
for name,(p,q) in zip(('lower','upper'),(A,B)):
    h=q//gcd(p,q)
    z=(h*(c*b-a*d))//(b*d)
    print(643,name,'reduced denominator bits',h.bit_length(),
          'floor(height times width) bits',z.bit_length())
    assert z>10**100
