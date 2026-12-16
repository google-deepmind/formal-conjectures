"""344. Integer polynomial certificates and exhaustive normalized starts."""
from math import isqrt, comb

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v

u=[0,1,-1]
h=mul(mul(u,u),mul(u,u))
h=mul(h,[1,-4,4])
assert len(h)==11
# 5^5 z^4(1-4z) <= 1 on [0,1/4] by AM-GM.
# Verify the stronger exact factorization.
assert mul([1,-10,25],[1,10,75,500])==[1,0,0,0,-3125,12500]
def certificate(M):
    q,r=divmod(M-2,10)
    p=[1]
    for _ in range(q): p=mul(p,h)
    for _ in range(r//2): p=mul(p,u)
    assert len(p)<=M-1 and any(p)
    H=3125**q*4**(r//2)+1
    return p,H,2*H*(H+1)

limit=10**6
counts=[0]*6
found=[]
for g in range(1,isqrt(2*limit)+1):
    d=2*g+1
    offset=(d*d-1)//2
    if offset>limit: break
    for y in range((limit-offset)//d+1):
        x=offset+d*y
        b=x*x-y*y
        counts[2]+=1
        val=y*y+4*x+4
        w=isqrt(val)
        if w*w!=val: continue
        counts[3]+=1
        val=y*y+6*x+9
        z=isqrt(val)
        if z*z!=val: continue
        counts[4]+=1
        found.append((x,b,y,y+d,w,z))
        gaps=[(d-1)//2,(w-y-d-1)//2,(z-w-1)//2]
        assert all(t>0 for t in gaps)
        assert gaps[0]*gaps[2]>gaps[1]**2
        assert gaps[0]-2*gaps[1]+gaps[2]>0
        assert gaps[1]-gaps[2]>=1 and gaps[0]>4*(gaps[1]-gaps[2])
        val=y*y+8*x+16
        if isqrt(val)**2==val: counts[5]+=1
assert (246,60480,6,23,32,39) in found
assert counts[5]==0
print("344 x up to",limit,"counts for M=2 through 5",counts[2:])
print("344 least x, b, roots", min(found))
for M in (4,5,12,22,32,52):
    p,H,X=certificate(M)
    print("344 M, degree, minimum g0, minimum x",M,len(p)-1,H,X)
