"""ID 116. Exact avoidance polynomial in exp(-1/lcm(1,...,k))."""
from fractions import Fraction as F
from math import lcm, factorial
from collections import defaultdict

def avoid(k):
    L=lcm(*range(1,k+1))
    states={(1,0):F(1)}
    for j in range(1,k+1):
        next_states=defaultdict(F)
        for (mask,degree),v in states.items():
            total=F()
            for a in range(k//j+1):
                if mask>>k&1: break
                extended=(mask|(mask<<j))&((2<<k)-1)
                if mask==extended:
                    next_states[mask,degree]+=v
                    next_states[mask,degree+L//j]-=v*total
                    break
                w=F(1,j**a*factorial(a))
                next_states[mask,degree+L//j]+=v*w
                total+=w
                mask=extended
        states={s:v for s,v in next_states.items() if v}
    out=defaultdict(F)
    for (_,d),v in states.items(): out[d]+=v
    return L,{x:y for x,y in out.items() if y}

def free(p,t):
    sums={0}
    for i in range(1,t+1):
        new={(s+pow(i,-1,p))%p for s in sums}
        if 0 in new: return False
        sums.update(new)
    return True

for k in range(1,14):
    L,poly=avoid(k)
    assert poly and 0 not in poly
    for p in (2,3,5,7,11,13):
        for a in range(1,5):
            q=p**a
            if q>k or k>=p*q or not free(p,k//q): continue
            assert any(d%p==0 for d in poly)==(k%q!=0)
    print('116 k, nonzero terms',k,len(poly))
N=10000
cert=set()
for p in range(2,N+1):
    if any(p%i==0 for i in range(2,int(p**0.5)+1)): continue
    q=p
    while q<=N:
        for t in range(1,min(p,N//q+1)):
            if not free(p,t): break
            cert.add(q*t)
            if t*q+1<=N and (t*q+1)//q==t:
                cert.add(q*t+1)
        q*=p
print('116 adjacent pairs separated, larger index 2 to',N,len(cert))
