"""Enumerate the complete support-at-most-two fibres, except the Mersenne branch."""
from fractions import Fraction as F
from sympy import primerange
def exps(p,x):
    e=0
    z=F(1)
    assert x < F(p,p-1)
    while z < x:
        e+=1
        z+=F(1,p**e)
        if z<=x:yield p**e,z
def fibre(x):
    assert x>1
    R=set()
    for p in primerange(2,2+3//(x-1)):
        lim=F(p,p-1)
        if lim**2<=x:continue
        if lim==x:continue # impossible for odd p, p=2 is the Mersenne branch
        if x<lim:
            for a,z in exps(p,x):
                if z==x:
                    R.add(a)
                    continue
                y=x/z
                for q in primerange(p+1,1+y//(y-1)):
                    if y>=F(q,q-1):continue
                    for b,w in exps(q,y):
                        if y==w:R.add(a*b)
        else:
            for q in primerange(p+1,1+x//(x-lim)):
                if F(q,q-1)<=x/lim:continue
                # Need w > x/lim, so first cap p using the FULL geometric sum of q.
                # If x*(q-1)/q < lim there is no immediate upper bound on p's exponent.
                # Use the first q-power index strictly above x/lim instead.
                b=1
                w=F(1)
                while w<=x/lim:
                    b*=q
                    w+=F(1,b)
                for a,z in exps(p,x/w):
                    y=x/z
                    if y>=F(q,q-1):continue
                    for c,v in exps(q,y):
                        if y==v:R.add(a*c)
    return sorted(R)
for x in [F(2),F(9,5),F(12,7),F(7,3),F(3,2),F(8,5),F(4,3),F(9,8)]:
    print(606,x,fibre(x))
from sympy import divisor_sigma
cache={}
from sympy import primenu
for n in range(2,1001):
    if primenu(n)>2:continue
    x=F(int(divisor_sigma(n)),n)
    if x==2 or x<F(6,5):continue
    if x not in cache:cache[x]=fibre(x)
    assert n in cache[x]
    for a in cache[x]:
        assert primenu(a)<=2 and F(int(divisor_sigma(a)),a)==x
print(606,len(cache),'fibres checked')
