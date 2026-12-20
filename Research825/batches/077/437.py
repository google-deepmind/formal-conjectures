"""ID 437. Squared radii, closed disks, exact arithmetic throughout."""
from math import isqrt
from fractions import Fraction

def atan(q,m):
    return sum(Fraction((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(m))

# Machin identity, alternating series bounds
L=16*atan(5,16)-4*atan(239,17)
U=16*atan(5,17)-4*atan(239,16)
S=10**20
a,b=int(L*S),int(U*S)+1
assert b==a+1
def direct(t):
    m=isqrt(t)
    return 1+4*m+4*sum(isqrt(t-i*i) for i in range(1,m+1))

# A complete interval certificate over [X,2X], including limits from the left.
X=2**20
H=isqrt(isqrt(X))
A=[0]*(2*X+1)
for u in range(isqrt(2*X)+1):
    for v in range(isqrt(2*X-u*u)+1):
        A[u*u+v*v]+=(1 if u==0 else 2)*(1 if v==0 else 2)
count=0
full=grid=0
bad=uncertain=0
for t,jump in enumerate(A):
    count+=jump
    if t<1000 or t in (X,2*X) or (X<=t and t%2048==0):
        assert direct(t)==count
    if t<X:
        continue
    lo,hi=count*S-b*t,count*S-a*t
    mag=max(hi,-lo)
    full=max(full,mag)
    if t>X:
        full=max(full,jump*S-lo)
    if t%H==0:
        grid=max(grid,mag)
        if mag>6*H*S:
            bad+=1
            if max(lo,-hi)<=6*H*S:
                uncertain+=1
assert full<=grid+H*b
assert uncertain==0
print("437 X,step,points,threshold-6 outliers",X,H,X//H+1,bad)
print("437 ceilings for full, grid and grid+pi*step absolute errors",
      [(v+S-1)//S for v in (full,grid,grid+b*H)])
