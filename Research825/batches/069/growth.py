"""ID 396. Exact sample of a four-parameter family of reduced short models."""
from collections import Counter
from itertools import product
from math import isqrt

def cubic(x,A,B):
    return x**3+A*x+B
for p in (5,13):
    assert (4*11**3+27*4**2)%p!=0
    values=[cubic(i,11,4)%p for i in range(p)]
    doubles={((3*x*x+11)**2*pow(4*v,-1,p)-2*x)%p
             for x,v in enumerate(values) if pow(v,(p-1)//2,p)==1}
    if p==5:
        assert 0 not in values
    if p==13:
        assert doubles=={10} and doubles.isdisjoint([0,1,3])

T=522
ps=[p for p in range(2,2*T+1) if all(p%i for i in range(2,isqrt(p)+1))]
seen=Counter()
records=Counter()
maxht=0
for k,i,j,l in product((132,522),range(1,19),range(18),range(36)):
    a,b,w=390*i,1+390*j,2+65*l
    assert a<=T*T and b<=T*T and w<=T**3 and k%390==132
    c=k*k-a-b
    A=a*b+b*c+a*c+2*k*w
    B=w*w-a*b*c
    records['tested']+=1
    assert (A%65,B%65)==(11,4) and A%6==5 and A!=0
    assert abs(A)<=7*T**4 and abs(B)<=3*T**6
    if any(A%(p**4)==0 for p in ps):
        records['rejected']+=1
        continue
    assert all(cubic(x,A,B)==(k*x+w)**2 for x in (a,b,c))
    assert (a%13,b%13,c%13)==(0,1,3)
    h=k*k//3
    d1,d3=2*k,2*(w+k*h)
    roots=[x-h for x in [a,b,c]]
    assert sum(roots)==0
    for X in (0,1,2,3):
        x=X+h
        assert cubic(x,A,B)-(k*x+w)**2==(X-roots[0])*(X-roots[1])*(X-roots[2])
    assert max(d1**12,d3**4,*(t**6 for t in roots))<=4096*T**12
    maxht=max(maxht,4*abs(A)**3,27*B**2)
    seen[A,B]+=1
print('sample',records,'distinct',len(seen),'multiplicity',Counter(seen.values()),'maximum naive height',maxht)
