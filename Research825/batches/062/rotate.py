"""361. Hamming separation thresholds, using only exact fractions."""
from fractions import Fraction as F
def logbounds(t):
    z=F(t-1,t+1)
    lo=2*sum(z**i/i for i in range(1,241,2))
    return lo,lo+2*z**241/(241*(1-z*z))
a,b=logbounds(2)
c,d=logbounds(3)
D=F(317,200)
assert a>F(2,3) and d<D*a and c>b and 2*a>d
K=2438425051595107335801557824
# Certified neighbors around log2(3), denominators below K.
l,r,u,v=1,1,2,1
while r+v<K:
    if (l+u)*b<(r+v)*c:
        l,r=l+u,r+v
    else:
        assert (l+u)*a>(r+v)*d
        u,v=l+u,r+v
assert u*r-l*v==1 and u*a-v*d>F(1,2**120)
print('361 neighbors',l,r,u,v)
for P,h,t in [(217976794617,42,38),(2**80,98,80)]:
    assert P<=2**t
    G=sum(D**j for j in range(h+1))
    ratio=G*(F(t+121+h,P)+F(1,2**67))
    assert ratio<1
    print('361 period threshold, excluded Hamming radius, ratio upper millionths',
          P,h,1+int(ratio*10**6))
# Independent brute force of the exact one-candidate test for short periods.
for p in range(1,17):
    sol=[]
    for r in range(1,2**p):
        s,t=0,r
        for j in range(p):
            if t%2:
                s+=1
                t=3*t+1
            t//=2
        den=2**p-3**s
        if den>0 and t>=r and (t-r)%den==0:
            sol.append(r+2**p*((t-r)//den))
    assert sol==([1,2] if p%2==0 else [])
print("361 returns through period 16 checked")
