"""ID 386. Exhaust larger extensions of all integral Euler triples up to a d cutoff."""
from math import isqrt
LIMIT=10**22
pairs=seeds=steps=regular=0
largest_b=largest_c=0
r=2
while 64*(r*r-1)**2*(2*r)**2 < LIMIT:
    for a in range(1,r):
        b,rem=divmod(r*r-1,a)
        if rem or a>=b:
            continue
        c=a+b+2*r
        if 64*(a*b*(c-1))**2>=LIMIT:
            continue
        pairs+=1
        largest_b=max(largest_b,b)
        largest_c=max(largest_c,c)
        plus=4*r*(r*c-1)
        assert plus==a+b+c+2*a*b*c+2*isqrt((a*b+1)*(a*c+1)*(b*c+1))
        assert isqrt(a*plus+1)==2*r*(a+r)-1
        assert isqrt(b*plus+1)==2*r*(b+r)-1
        assert isqrt(c*plus+1)==2*r*c-1
        assert c<plus<=LIMIT
        seen=set()
        found=[]
        # Representatives 0 <= t < b. Generate via the smaller root x.
        for x0 in range(1,r):
            t,rem=divmod(x0*x0-1,a)
            if rem:
                continue
            y0=isqrt(b*t+1)
            if y0*y0!=b*t+1:
                continue
            assert 0<=t<b
            seeds+=1
            x,y=x0,y0
            while x*x<=a*LIMIT+1:
                d,rem=divmod(x*x-1,a)
                assert not rem and y*y==b*d+1 and d not in seen
                seen.add(d)
                steps+=1
                if d>c:
                    z=isqrt(c*d+1)
                    if z*z==c*d+1:
                        found.append(d)
                        assert z-x-y==1 and d==plus
                x,y=r*x+a*y,b*x+r*y
        assert found==[plus]
        regular+=len(found)
    r+=1
print('d cutoff, first r out, max b, max c',LIMIT,r,largest_b,largest_c)
print('pairs, seeds, iterates, regular larger extensions',pairs,seeds,steps,regular)
