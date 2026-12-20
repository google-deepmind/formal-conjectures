"""ID 509. Enumerate convergents first. Independent of interval pruning."""
from pathlib import Path
import runpy
from math import prod
from sympy import sqrt_mod
data=runpy.run_path(str(Path(__file__).with_name('509.py')))
triples=data['triples']
roots={t[2] for t in triples}
def cf(a,b):
    p,q,r,s=0,1,1,0
    while b:
        j,m=divmod(a,b)
        p,q,r,s=r,s,p+j*r,q+j*s
        yield r,s
        a,b=b,m

pairs=total=strip=known=0
for a,b,c in triples[2:]:
    d=c if c%2 else c//2
    got=set()
    for i in sqrt_mod(-1,d*d,all_roots=True):
        s=(i+3*c*pow(2,-1,d*d))%(d*d)
        assert (s*s-3*c*s+1)%(d*d)==0
        pairs+=1
        for k,x in cf(s,d*d):
            if 2*x*x>=c:break
            y=x*s-k*d*d
            if not x<=y<=c:continue
            total+=1
            if not (3*x-1)*y<c<3*x*y:continue
            strip+=1
            if c%2==0 and not x%2==y%2==1:continue
            assert x*x+y*y+c*c==3*x*y*c and x in roots
            got.add((x,y))
    assert got=={(a,b)}
    known+=1
print('slopes, sorted candidates, strip hits, recovered',pairs,total,strip,known)
