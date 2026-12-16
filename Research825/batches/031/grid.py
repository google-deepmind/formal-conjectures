"""ID 201. Arithmetic bounds and small comparisons. No general grid traversal."""
from itertools import product,combinations
from math import comb
from fractions import Fraction as F


def sizes(n,d):
    k=n//2
    N=2*d**n
    m=d**k
    L=(N+1)**2+2*comb(n,k)*m*m*(N+1)**2
    # log2 of height at most B; the formal grid denominator is 16*L*2^B.
    B=5**N*(1+L.bit_length()+(2*N+2)*(4*L).bit_length())
    return N,L,B


def potential(n,d,point):
    # point is a map from words to integer real/imaginary pairs, denominator two.
    m=d**(n//2)
    s=sum(a*a+b*b for a,b in point.values())
    cost=(s-4)**2
    for cut in combinations(range(n),n//2):
        def row(x):return tuple(x[j] for j in cut)
        def col(x):return tuple(x[j] for j in range(n) if j not in cut)
        gram={}
        for x,(a,b) in point.items():
            for y,(c,e) in point.items():
                if col(x)!=col(y):continue
                key=(row(x),row(y))
                r,t=gram.get(key,(0,0))
                gram[key]=(r+a*c+b*e,t+b*c-a*e)
        cost+=m*m*sum(r*r+t*t for r,t in gram.values())-8*m*s+16*m
    return F(cost,16)

# The global phase of (1+i)/2 on two words makes exact dyadic tests possible.
for n in (2,3,4):
    V=potential(n,2,{(0,)*n:(1,1),(1,)*n:(1,1)})
    assert V==(24 if n==4 else 0)
    print('201 dyadic GHZ potential',n,V,'parameters',sizes(n,2))
# Exact independent negative test. 33*s^2-50*s+25 at s=25/33.
assert 25-F(625,33)==F(200,33)
for n in (2,3,4):
    hist={}
    words=list(product(range(2),repeat=n))
    for a,b in combinations(words,2):
        cost=potential(n,2,{a:(1,1),b:(1,1)})
        hist[cost]=hist.get(cost,0)+1
    print('201 two-word potential histogram',n,sorted(hist.items()))
    if n==4:assert min(hist)>=F(200,33)
