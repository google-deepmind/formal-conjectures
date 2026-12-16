"""Sharp mass bound from the first two triple-phase moments only."""
from fractions import Fraction as F


def test(d):
    n=d*d-2
    a2=(d-2)**2*(d+1)
    c=F(n-2,2)
    s=F(n+2,2)
    det=n*c-a2
    assert 2*det==d**3*(d-2)>0
    assert n*s-det==d*d*(d-1)
    interior=a2*s*s<=(n*s-det)**2
    assert interior==(d<=5)
    if interior:
        kmin=1/s+(c-a2*s/(n*s-det))/det
        assert 1/kmin==d*(d-1)//2
        return d*(d-1)//2
    # m*(c+n-2*A) <= det
    def fits(m):
        lhs=m*(c+n)-det
        return lhs<=0 or lhs*lhs<=4*m*m*a2
    lo,hi=0,n+1
    while lo+1<hi:
        mid=(lo+hi)//2
        if fits(mid):
            lo=mid
        else:
            hi=mid
    assert fits(lo) and not fits(lo+1)
    return lo


for d in range(3,10001):
    m=test(d)
    assert 3*m>=d*d-2 and 2*m<=d*d-2
    if d<=10 or d in (56,75,100,1000,10000):
        print('191',d,'count',d*d-2,'max multiplicity bound',m)
