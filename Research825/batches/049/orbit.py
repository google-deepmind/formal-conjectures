"""ID 297. Rational tests of the mixed two-vector bound."""
from fractions import Fraction as F
from itertools import permutations

def poly(x):
    return 2-3*x-2*x*x+x**3

lo,hi=F(0),F(1)
for _ in range(50):
    mid=(lo+hi)/2
    if poly(mid)>0:
        lo=mid
    else:
        hi=mid
assert poly(lo)>0>poly(hi)
upper=2*hi**2*(1-lo)/(1+lo**2)**2
lower=2*lo**2*(1-hi)/(1+hi**2)**2
assert F(16093499,10**8)<lower<upper<F(160935,10**6)
assert (1-upper)*F(1091698,10**6)**2>1
print('297 optimal scalar loss between 0.16093499 and 0.160935')

# Diagonal PSD test over rational boundary and exterior points.
count=0
for i in range(1,51):
    x=F(i,51)
    a=(1-x*x)/(1+x*x)
    lam=(1+x)/2
    loss=(1-lam)*(1-a*a)
    assert 2*lam*(1-lam)==a/(1+a)
    for j in range(101):
        t=(1+a)*F(j,50)
        g=max(2*a*t,t*t+a*a-1)
        for excess in (0,F(1,4),2):
            h=g+excess
            det=lam*h*((1-lam)*h+loss)-a*a*t*t
            assert det>=0
            if excess==0 and j in (0,50):
                assert det==0
            count+=1
print('297 rational PSD tests',count)

# Four distinct points per spectrum. Coordinates are scaled by 15.
A=[(-15,0),(15,0),(0,0),(3,18)]
B=[(0,15),(3,0),(0,-15),(0,20)]
def cost(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))
def directed(X,Y):
    return max(min(cost(x,y) for y in Y) for x in X)
assert max(directed(A,B),directed(B,A))<450
assert min(max(cost(a,b) for a,b in zip(A,p)) for p in permutations(B))==450
assert min(cost(a,b) for a in A[:2] for b in [B[0],B[2],B[3]])==450
print('297 exact witness: squared matching and orbit distances = 450/225')
