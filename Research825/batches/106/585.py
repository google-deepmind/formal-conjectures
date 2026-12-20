"""ID 585. Mixed discrete curvature with clipping. All ratios exact."""
from fractions import Fraction
from math import prod

def profile(brick):
    counts=[0]*15
    seen={(0,0)}
    def visit(x,y,k,mult):
        counts[k]+=mult
        if k==14:
            return
        steps=((1,0),(-1,0),(0,1-2*((x+y)%2))) if brick else ((1,0),(-1,0),(0,1),(0,-1))
        if not brick and k==0:
            steps=((1,0),)
            mult=4
        for u,v in steps:
            p=x+u,y+v
            if p not in seen:
                seen.add(p)
                visit(p[0],p[1],k+1,mult)
                seen.remove(p)
    visit(0,0,0,1)
    assert counts[:4]==([1,3,6,12] if brick else [1,4,12,36])
    print("585", "brick" if brick else "square",counts)
    return counts

r=list(map(Fraction,profile(False),profile(True)))
d=[None]+[r[i-1]*r[i+1]/r[i]**2 for i in range(1,14)]
for M in range(1,14):
    for N in range(1,M+1):
        assert prod(d[i]**min(i,N) for i in range(1,M+1))==(r[M+1]/r[M])**N/r[N]
print('585 checked 91 clipped products, curvature signs', ''.join('+' if x>1 else '-' if x<1 else '0' for x in d[1:]))
