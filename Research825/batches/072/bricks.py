"""Finite searches bounded by the *smallest* edge. Python 3.9+."""
from math import gcd,isqrt
from itertools import combinations
def sq(n):
    return isqrt(n)**2==n
def neighbors(x):
    # (hyp-y)(hyp+y) = x^2
    for d in range(1,x):
        q,r=divmod(x*x,d)
        if r==0 and (q-d)%2==0 and (q-d)//2>x:
            yield (q-d)//2
def val(y,p):
    k=0
    while y%p==0:
        k+=1
        y//=p
    return k
def check(s):
    for p,gap,cap in [(2,2,1),(3,1,1),(5,1,2),(11,1,2)]:
        v=sorted(val(a,p) for a in s)
        assert all(t-u>=gap for u,t in zip(v,v[cap:]))
for p in (3,5,11):
    S={i*i%p for i in range(p)}
    U=S-{0}
    assert all(2*x%p not in S for x in U)
    print('unit-square pairs',p,[(x,y) for x,y in combinations(sorted(U),2) if (x+y)%p in S])
    assert not any(all((x+y)%p in S for x,y in combinations(t,2)) for t in combinations(U,3))
tri=primitive=near=tests=0
first=None
for x in range(1,5001):
    N=sorted(neighbors(x))
    if x<=100:
        assert N==[y for y in range(x+1,x*x//2+1) if sq(x*x+y*y)]
    for y,z in combinations(N,2):
        tests+=1
        if not sq(y*y+z*z):continue
        tri+=1
        primitive+=gcd(x,y,z)==1
        assert not sq(x*x+y*y+z*z)
        check([x,y,z])
        for w in N:
            if w<=z:continue
            add=sq(y*y+w*w)+sq(z*z+w*w)
            assert add<2
            if add==1:
                near+=1
                first=first or (x,y,z,w)
print('probes, triangles, primitive, ordered near hits, first',tests,tri,primitive,near,first)
from math import factorial
def threshold(n):
    k=sum(i//2 for i in range(n))
    A=2**(n*(n-1))*3**(n*(n-1)//2)*55**k
    B=A*2**(n-1)*factorial(n-1)
    lo,hi=0,1
    while hi**(2*n-1)<=B:hi*=2
    while lo+1<hi:
        m=(lo+hi)//2
        if m**(2*n-1)>B:hi=m
        else:lo=m
    assert (hi-1)**(2*n-1)<=B<hi**(2*n-1)
    return hi
for n in (3,4,5,8,10,20,50):
    print('n, necessary minimum side',n,threshold(n))
assert [(a,b) for a,b in combinations([85,132,351,720],2) if not sq(a*a+b*b)]==[(85,351)]
