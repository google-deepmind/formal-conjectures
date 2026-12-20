"""One-sided integer-only comparison filter. None means undecided."""
from math import isqrt,prod
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction as F
def compare(L,t,b=0):
    D=1<<b
    lo=hi=F(0)
    strict=False
    for a in L:
        n=a*D*D
        u=isqrt(n)
        r=n-u*u
        if not r:
            lo+=u
            hi+=u
            continue
        strict=True
        lo+=u+F(r,2*u+1)
        hi+=u+min(F(r,2*u),1-F(2*u+1-r,2*u+2))
    if hi<=D*t:return True
    if lo>D*t or (strict and lo==D*t):return False
    return None

if __name__=='__main__':
    C=Counter()
    for m in range(5):
        for L in combinations_with_replacement(range(19),m):
            t=sum(isqrt(a<<160) for a in L)>>80
            for z in [t,t+1]:
                a=compare(L,z)
                b=compare(L,z,80)
                assert b is not None and (a is None or a==b)
                C[str(a)]+=1
    print(612,sorted(C.items()))
    for j in [2,8,32,128,512]:
        m=2**j
        L=[m*m-1,m*m+1]
        assert compare(L,2*m) is True
        assert sum(isqrt(a<< (2*j)) for a in L)+2>2*m*m
    print(612,'tangent resolves all five near ties')
