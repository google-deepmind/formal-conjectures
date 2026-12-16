"""Necessary coordinate constraints for five SIC dimensions. Integer arithmetic."""
from math import comb
from fractions import Fraction


def prime(n):
    return n >= 2 and all(n%k for k in range(2,n))


def vanishes(indices, p, q):
    # q a positive power of p. Reduce using Phi_q(X)=sum X^(j*q/p).
    v = [0]*q
    for i in indices:
        v[i%q]+=1
    return all(v[i]==v[(i+q//p)%q] for i in range(q))


for d in (58,59,60,64,68):
    h = d*(d+1)//2
    assert min(n for n in range(1,d*d+1) if 2*d*n>=d*d*(d+1))==h
    common = Fraction(h,2)
    if common.denominator>1:
        assert d==58 and 4*common==d*(d+1)
        print(d, h, 'two saturated rows impossible, required', common)
        continue
    L = int(common)
    choices=[]
    for p in range(2,L+1):
        if not prime(p):
            continue
        block = 4 if p==2 else p
        if L%block==0:
            choices.append(p)
            for q in (block,block*2 if p==2 else block*p):
                z=list(range(0,q,q//block))*(L//block)
                assert len(z)==L and vanishes(z,p,q) and vanishes([2*i for i in z],p,q)
    k=d-1 if d%2==0 else d
    b=(d+1)//2
    total=k*h
    square=total+2*comb(k,2)*L
    assert total*b==square and total%b==0
    assert d*d-total//b==int(d%2==0)
    assert all(x*(b-x)>0 for x in range(1,b))
    print(d,h,L,'prime bases',choices,'rows',k,'nonempty columns', total//b,'weight',b)

# Distinct column intersections and their first two factorial moments.
from itertools import combinations
for d,p in ((59,59),(60,61),(64,13),(68,23)):
    odd=d%2
    b=(d+1)//2
    k=d-1+odd
    n=d*d-1+odd
    h=d*(d+1)//2
    L=h//2
    residues=[r for r in range(b+1) if ((1-odd+2*r)**2-(d+1))%p==0]
    count=comb(n,2)
    first=k*comb(h,2)
    second=2*comb(k,2)*comb(L,2)+first
    mean=Fraction(first,count)
    var=Fraction(second,count)-mean**2
    print(d,p,residues,mean,var)
    if d<=60:
        assert mean<min(residues)
    else:
        lo=max(r for r in residues if r<=mean)
        hi=min(r for r in residues if r>=mean)
        assert var < (mean-lo)*(hi-mean)
