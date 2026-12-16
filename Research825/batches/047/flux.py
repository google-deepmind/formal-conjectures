"""ID 289. Enclose the vertical boundary coefficient and test multiplicities."""
from fractions import Fraction as F
from itertools import product
from math import prod

def artanh2(u):
    assert 0<=u<=F(1,3)
    v=2*sum(u**j/j for j in range(1,35,2))
    return v,v+2*u**35/(35*(1-u*u))

l2=artanh2(F(1,3))
def logs(n):
    k=n.bit_length()-1
    return tuple(k*a+b for a,b in zip(l2,artanh2(F(n-2**k,n+2**k))))

B=4096
prime=[True]*(B+1)
lo=hi=0
units=10**22
for p in range(2,B+1):
    if not prime[p]: continue
    for j in range(2*p,B+1,p):prime[j]=False
    a,b=logs(p)
    n=p
    j=1
    while n<=B:
        lo+=units*j*a**3//(n**4)
        hi-=(-units*j*b**3)//(n**4)
        n*=p
        j+=1
# Decreasing integrand, integral from B to infinity of log(x)^3/x^4.
u=logs(B)[1]
tail=(u**3+u**2+2*u/3+F(2,9))/(3*B**3)
low,high=F(lo,units),F(hi,units)+tail
assert high-low<F(1,10**8)
print("289 D enclosure in billionths",low*10**9//1,-(-high*10**9//1))

# P'/P has one simple pole per distinct root. Count via residues
# after cancellation for P = product (X-i)^m_i.
tot=0
for ms in product(range(5),repeat=6):
    roots=[i for i,m in enumerate(ms) if m]
    for i in roots:
        value=sum(ms[j]*prod(i-k for k in roots if k!=j) for j in roots)
        assert value==ms[i]*prod(i-k for k in roots if k!=i)!=0
    loss=sum(ms)-len(roots)
    assert loss<=sum(m for m in ms if m>1)<=2*loss
    tot+=1
print("289 multiplicity arrays",tot)
