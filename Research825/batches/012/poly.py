"""ID 064. Degree accounting and prime-power tests from Korsky's construction."""
from collections import Counter
from itertools import product
from math import gcd

def degrees():
    # Values are exponents of L = log(1/eps). Constants have exponent 0.
    logP = 1
    logB = 2*logP
    n = max(logB,1)-logP
    logD = 2*(n+logP)
    alogP = max(logP,logB,logD)
    logH = 2*alogP
    count = logH
    d = count+1
    logm = logH+d
    logU = max(logH,d+1)
    Y = max(4*logm,d)
    logN = d+max(1,logm,logU)
    s = logN
    logT = max(1,logU,logm)
    logDen = d+s+logT
    logMl = max(logDen,Y+1)+logH
    logM = logMl+count
    def cost(h):
        r = max(h,logH)
        t = r-logP
        logJ = max(logH,t+logP,n+logP)
        return n+t+logJ
    total = max(cost(logM),count+d+cost(logMl),count+logN)
    assert (logH,d,logm,logU,Y,logN,logDen,logMl,logM,total)==(8,9,17,10,68,26,52,77,85,171)
    print('064 L-degrees: log H, d, log m0, log U, Y, log N, log D, log Ml, log M, cost',
          logH,d,logm,logU,Y,logN,logDen,logMl,logM,total)
    # If 2^m <= 1/eps < 2^(m+1), then log(1/eps) < m+1.
    # (m+1)^200 <= 2^m for all m >= 4096 by this base and decreasing ratio.
    m=4096
    assert (m+1)**200 <= 2**m and (m+2)**200 < 2*(m+1)**200

def test(p):
    q=p*p
    ratios=Counter()
    for x,y in product(range(q),repeat=2):
        norm=x*x+y*y
        if gcd(norm,q)!=1:
            continue
        r=pow(norm,-1,q)
        ratios[(r*(x*x-y*y)%q,2*r*x*y%q)]+=1
    assert len(set(ratios.values()))==1
    assert set(ratios)=={(x,y) for x,y in product(range(q),repeat=2) if (x*x+y*y)%q==1}
    base=Counter((x%p,y%p) for x,y in ratios)
    assert len(base)==p+(1 if p%4==3 else -1) and set(base.values())=={p}
    tests=0
    for a,b in product(range(p),repeat=2):
        if not (a or b):
            continue
        singular=0
        for x,y in base:
            if (b*x-a*y)%p==0:
                singular+=1
                continue
            values={(a*u+b*v)%q for u,v in ratios if (u%p,v%p)==(x,y)}
            assert len(values)==p
            tests+=1
        assert singular<=2
    print('064 p, norm-one ratios mod p^2, regular lifted projections',p,len(ratios),tests)

if __name__=='__main__':
    assert __debug__
    degrees()
    for p in (3,5,7,11,13,17,19):
        test(p)
