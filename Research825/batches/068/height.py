"""ID 391. Exact height census and certificates for independent rational points."""
from math import isqrt, prod
from functools import lru_cache
from collections import Counter
from itertools import combinations

PRIMES = (5,7,11,13,17,19,23,29,31)
def f(x,a,b):
    return x*x*x+a*x+b

@lru_cache(None)
def local(p,a,b):
    if (4*a**3+27*b*b)%p==0:
        return None
    vals = [f(t,a,b)%p for t in range(p)]
    db = {((3*t*t+a)**2*pow(4*v,-1,p)-2*t)%p
          for t,v in enumerate(vals) if pow(v,(p-1)//2,p)==1}
    return 0 not in vals, db

print('family reductions',local(5,1,4),local(13,11,4))
assert local(5,1,4)[0]
assert {0,1,3}.isdisjoint(local(13,11,4)[1])

def independent(a,b):
    pts = []
    for x in range(-20,21):
        v = f(x,a,b)
        if v>0 and isqrt(v)**2==v:
            pts.append((x,isqrt(v)))
    if len(pts)<2:
        return False
    data = [(p,local(p,a%p,b%p)) for p in PRIMES]
    if not any(z and z[0] for _,z in data):
        return False
    for (x,y),(t,u) in combinations(pts,2):
        for p,z in data:
            if z is None or (t-x)%p==0:
                continue
            plus = (((u-y)*pow(t-x,-1,p))**2-x-t)%p
            if {x%p,t%p,plus}.isdisjoint(z[1]):
                return True
    return False

def counter(H):
    X = 0
    while 4*(X+1)**3<=H:
        X += 1
    Y = isqrt(H//27)
    primes = [p for p in range(2,max(X,Y)+1)
              if (p*p<=X or p**3<=Y) and all(p%q for q in range(2,isqrt(p)+1))]
    counts = Counter()
    certified = 0
    for a in range(-X,X+1):
        for b in range(-Y,Y+1):
            if 4*a**3+27*b*b==0:
                continue
            if any(a%p**4==0 and b%p**6==0 for p in primes):
                continue
            u = prod(p for p in primes if a%p**2==0 and b%p**3==0)
            aa,bb=a//(u*u),b//(u**3)
            assert all(aa%p**2 or bb%p**3 for p in primes)
            assert max(4*abs(a)**3,27*b*b)==u**6*max(4*abs(aa)**3,27*bb*bb)
            counts[u]+=1
            certified+=independent(a,b)
    print(H,sum(counts.values()),sorted(counts.items()),certified)

for H in [3,4,26,10**4,10**5,10**6]:
    counter(H)

T=1300
seen=set()
for h in range(130,T+1,130):
    for v in range(2,T+1,130):
        for u in range(3*T+4,4*T+1,130):
            a=u*u-v*v-3*h*h-3*h-1
            b=v*v-h**3-a*h
            assert 4*T*T<a<=16*T*T and abs(b)<=18*T**3
            if any(a%i**4==0 for i in range(2,isqrt(isqrt(a))+1)):
                continue
            assert f(h,a,b)==v*v and f(h+1,a,b)==u*u
            assert (a%65,b%65)==(11,4)
            assert ((u-v)**2-2*h-1)%13==3
            assert (a,b) not in seen
            seen.add((a,b))
print('parametric family at T=1300',len(seen))
