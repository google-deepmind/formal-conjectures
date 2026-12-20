"""Exact sign by rational square-class cancellation and dyadic enclosure."""
from fractions import Fraction as F
from math import isqrt,comb
from itertools import product
def sign(L,R):
    groups={}
    for A,d in [(L,1),(R,-1)]:
        for x in A:
            if x==0:continue
            for y in groups:
                b=isqrt(x*y)
                if b*b==x*y:
                    groups[y]+=F(d*b,y)
                    break
            else:groups[x]=F(d)
    terms=[(x*c.numerator**2,c.denominator,1 if c>0 else -1) for x,c in groups.items() if c]
    if not terms:return 0,0,0
    reps=[1]
    for x,_,_ in terms:
        if not any(isqrt(x*y)**2==x*y for y in reps):reps+= [x*y for y in reps]
    B=sum(isqrt(x)+1 for x,_,_ in terms)
    from math import prod
    Q=prod(q for x,q,d in terms)
    cap=(len(reps)-1)*(B*Q).bit_length()+Q.bit_length()+len(terms).bit_length()+1
    b=1
    while True:
        lo=sum(F(d*isqrt(x<<(2*b))-(d<0),q) for x,q,d in terms)
        hi=lo+sum(F(1,q) for _,q,_ in terms)
        if lo>0 or hi<0:return (1 if lo>0 else -1),len(reps),b
        assert b<cap
        b=min(2*b,cap)
if __name__=='__main__':
    assert sign([0,2,8],[18])==(0,0,0)
    for k in range(2,13):
        N=10**12
        A=[(N+i)*comb(k,i)**2 for i in range(k+1)]
        s,d,b=sign(A[::2],A[1::2])
        assert s==-1
        print(613,k,d,b)
    # 63 distinct square classes from six generators.
    A=[1]
    for p in (2,3,5,7,11,13):A+=[p*x for x in A]
    assert sign(A[1:],[])[1]==64
    for m in range(8):
        for L in product(range(5),repeat=m):
            u=L.count(1)+2*L.count(4)
            assert sign(list(L),[u*u]+[2]*L.count(2)+[3]*L.count(3))[0]==0
    print(613,'small cancellation tests passed')
