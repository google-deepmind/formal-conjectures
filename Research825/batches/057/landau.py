"""ID 336. Rational bounds on B(1/3,5/6)/6 and coefficient exclusions."""
from fractions import Fraction as Q

def partial(k,h):
    # Integral from zero to one half of t^(a-1)(1-t)^(b-1).
    a,b=Q(k,6),Q(h,6)
    d=10**14
    lo,hi=0,d
    while lo+1<hi:
        m=(lo+hi)//2
        if m**6*2**k<d**6:
            lo=m
        else:
            hi=m
    assert lo**6*2**k<d**6<=hi**6*2**k
    s,t=0,Q(1)
    for n in range(50):
        s+=t/(a+n)
        t*=Q(n+1-b,2*(n+1))
    return Q(lo,d)*s,Q(hi,d)*(s+2*t/(a+50))

a,b=partial(2,5)
c,d=partial(5,2)
assert Q(543258965342,10**12)<(a+c)/6<(b+d)/6<Q(543258965343,10**12)
print('336 scaled gamma ratio floor at 10^12',543258965342)

y,r=Q(135,1000),Q(85,100)
for C,tail in [(Q(103,100),0),(Q(102,100),Q(35,1000))]:
    bound=(C/(1-y)-1+5*y*y*tail)/(3*y)
    margin=r-r**3*bound-r**4*tail-C*Q(544,1000)
    assert margin>0
    print('336 ratio, tail, cubic bound, strict margin',C,tail,bound,margin)
