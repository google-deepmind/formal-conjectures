"""Exact simultaneous exclusion of short integer relations in four weights."""
from fractions import Fraction as Q
from math import factorial
from bisect import bisect_left
from itertools import product

def atan(q):
    # 80 terms, last term negative. Next omitted term bounds the tail.
    a=sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(80))
    return a,a+Q(1,161*q**161)
a,b=atan(5)
c,d=atan(239)
pi=(16*a-4*d,16*b-4*c)
s=sum(Q(1,factorial(i)) for i in range(81))
e=(s,s+Q(2,factorial(81)))
S=tuple(x+y for x,y in zip(e,pi))
P=tuple(x*y for x,y in zip(e,pi))
one=(Q(1),Q(1))
def cubic(t):
    return [one,t,tuple(x*x for x in t),tuple(x**3 for x in t)]
def test(name,boxes,H=300):
    D=10**60
    w=[int(a*D) for a,b in boxes]
    assert all(0<=a*D-i<=b*D-i<1 for (a,b),i in zip(boxes,w))
    r=range(-H,H+1)
    left=sorted((i*w[0]+j*w[1],i,j) for i in r for j in r)
    assert all(u[0]<v[0] for u,v in zip(left,left[1:]))
    values=[u[0] for u in left]
    best=10**100
    for k,l in product(r,repeat=2):
        t=-k*w[2]-l*w[3]
        pos=bisect_left(values,t)
        for h in (pos-1,pos,pos+1):
            if 0<=h<len(left):
                v,i,j=left[h]
                if (i or j or k or l) and abs(v-t)<best:
                    best=abs(v-t)
                    near=(i,j,k,l)
    assert best>4*H
    assert abs(sum(i*j for i,j in zip(w,near)))==best
    if H<=5:
        assert best==min(abs(sum(i*j for i,j in zip(w,u)))
                         for u in product(r,repeat=4) if any(u))
    print(name,H,(2*H+1)**4-1,near,'lower bound numerator over 10^60',best-4*H)
