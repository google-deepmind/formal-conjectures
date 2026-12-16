"""ID 373. Exact truncated biased-cube projection and a low-moment obstruction."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, gcd, isqrt

X = 1202604
L = 14
P = 2*3*5
rho = F(P,8*L)
r = rho/(1-rho)
prime = bytearray([1])*(2*X+L*L+1)
prime[:2] = bytes(2)
for p in range(2,isqrt(len(prime)-1)+1):
    if prime[p]:
        prime[p*p::p] = bytes(len(prime[p*p::p]))

for h in (49,98,196):
    offsets = [i for i in range(1,h+1) if gcd(i,P)==1]
    s = len(offsets)
    mu = s*rho
    d = ceil(2*mu)
    Z = sum(comb(s,k)*r**k for k in range(d+1))
    # For t>=1 the prefix sum of coefficients equals a single coefficient
    # after cancelling (1-w) against the generating function of partial sums.
    Q = [Z]+[sum((-1)**i*comb(t-1,i)*comb(s-t,d-i)*r**(d-i)
                 for i in range(d+1)) for t in range(1,s+1)]
    f = [(1-t)*(q/Z)**2 for t,q in enumerate(Q)]
    law = [comb(s,t)*rho**t*(1-rho)**(s-t) for t in range(s+1)]
    assert sum(law)==1 and f[0]==1 and max(f[1:])==0
    model = sum(p*v for p,v in zip(law,f))
    assert 0 < model == (Z-mu*comb(s-1,d)*r**d)/Z**2 <= law[0]
    b = min(s,int(s*r))
    alt = law.copy()
    for j in range(b+1):
        alt[j] -= law[0]*(-1)**j*comb(b,j)
    assert min(alt)>=0 and alt[0]==0 and sum(alt)==1
    for k in range(b):
        assert sum((p-q)*comb(j,k) for j,(p,q) in enumerate(zip(law,alt)))==0
    windows = Counter()
    for x in range((-X)%P+X,2*X+1,P):
        t = sum(prime[x+i] for i in offsets)
        assert t==sum(prime[x+1:x+h+1])
        windows[t]+=1
    A = sum(windows.values())
    actual = sum(count*f[t] for t,count in windows.items())/A
    assert actual <= F(windows[0],A)
    print('H,s,d,matched order,starts,empty,min',h,s,d,b-1,A,windows[0],min(windows))
    print('floor ppb: binomial empty, model lower, observed lower',
          *(int((u*10**9)//1) for u in (law[0],model,actual)))
