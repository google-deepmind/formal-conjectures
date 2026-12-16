"""ID 288. Exact quadratic-ring certificate and integer tests of interval boundaries."""
from itertools import product
from collections import Counter

# Pairs (a,b) represent a+b sqrt(2). Coefficients in order of increasing degree.
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    a,b=x
    c,d=y
    return a*c+2*b*d,a*d+b*c
def times(n,x):
    return mul((n,0),x)
def sub(x,y):
    return add(x,times(-1,y))
def nonneg(x):
    a,b=x
    if a>=0:
        return b>=0 or a*a>=2*b*b
    return b>=0 and 2*b*b>=a*a

zero=(0,0)
one=(1,0)
w=(-1,1)
v=(2,-1)
lam=(3,-2)
p=(-4,3)
assert all(nonneg(x) for x in (w,v,lam,p,sub(one,lam)))
assert add(w,v)==add(times(2,p),times(3,lam))==one
# Dual after subtracting lambda. RHS p*(1+x)*(1+2*sqrt(2)*x+2*x*x).
lhs=[p,add(p,times(4,lam)),add(times(2,p),times(4,lam)),times(2,p)]
assert lhs==[mul(p,a) for a in ((1,0),(1,2),(2,2),(2,0))]
# cos(3*pi*n/4) doubled. v / (2+sqrt(2)) = lambda.
assert mul(lam,(2,1))==v
def F(n):
    c=((2,0),(0,-1),zero,(0,1),(-2,0),(0,1),zero,(0,-1))[n%8]
    return add(times(n%2,w),mul(lam,sub((2,0),c)))
assert [F(n) for n in range(8)]==[zero,one,times(2,lam),times(3,lam),
                                    times(4,lam),times(3,lam),times(2,lam),one]
assert nonneg(sub(times(7,lam),one))
print('288 spectrum in Z[sqrt(2)]', [F(n) for n in range(8)])

# A slot has 0..3 copies on the line and 0..1 symmetric off-line pairs.
# Integer endpoints permit exact quadrature by unit intervals.
results=Counter()
for slots in product(product(range(4),range(2)),repeat=4):
    masses=[m+2*b for m,b in slots]
    N=sum(masses)
    simple=sum(m==1 for m,b in slots)
    for h in range(1,6):
        E=zero
        for a in range(1-h,5):
            n=sum(z for j,z in enumerate(masses,1) if a<j<=a+h)
            E=add(E,F(n))
        upper=times(h,add(times(simple,one),times(N-simple,lam)))
        assert nonneg(sub(upper,E))
        results[E==upper]+=1
print('288 slot/width tests, equality',sum(results.values()),results[True])
