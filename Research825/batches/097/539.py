"""Finite decision tree at each fixed number of odd prime factors.
No externally supplied bound on primes or exponents. Python 3."""
from fractions import Fraction as F
from math import isqrt, prod
from collections import Counter

def ratio(p,a):
    return F(p**(a+1)-1, (p-1)*p**a)

def solve(k):
    found=[]
    visits=Counter()

    def rec(fixed, free, last, remaining):
        value=prod((ratio(p,a) for p,a in fixed),start=F(1))
        cap=value*prod(F(p,p-1) for p,b in free)
        low=value*prod(ratio(p,b) for p,b in free)
        if low>=2:
            visits['base']+=1
            if low==2 and remaining==0:
                found.append(tuple(sorted(fixed+free)))
            return
        assert cap!=2
        if cap<2:
            visits['prime']+=1
            q=last+2
            while cap*F(q,q-1)**remaining>2:
                if all(q%p for p in range(3,isqrt(q)+1,2)):
                    rec(fixed,free+((q,1),),q,remaining-1)
                q+=2
            return
        visits['exponent']+=1
        t=max(b for p,b in free)
        while value*prod(ratio(p,t) for p,b in free)<=2:
            t+=1
        for i,(p,b) in enumerate(free):
            # First small exponent gets fixed. Earlier free ones must be large.
            rest=tuple((u,t) for u,v in free[:i])+free[i+1:]
            for a in range(b,t):
                rec(fixed+((p,a),),rest,last,remaining)
    rec((),(),1,k)
    return found,dict(visits)

for k in range(1,5):
    answer,states=solve(k)
    print("539 k, solutions, states",k,answer,states)
    assert not answer
