"""Finite bridge for all positive coprime starts, including arbitrarily large ones."""
from math import gcd,isqrt
from collections import defaultdict
L=250000
records=[(x*x-1)//24+1 for x in range(1,isqrt(24*L-23)+1) if gcd(x,6)==1]
assert records[:7]==[1,2,3,6,8,13,16]
assert all(records[k+1]-records[k]==(k+1 if k%2==0 else k//2+1) for k in range(len(records)-1))
starts=hits=0
ties=set()
for q in range(1,513):
    groups=defaultdict(list)
    for x in range(1,q+1):
        if gcd(x,q)==1:
            groups[x*x%q].append(x)
    for xs in groups.values():
        r=len(xs)
        for j,x in enumerate(xs):
            starts+=1
            for i in range(len(records)+1):
                m,b=divmod(j+i,r)
                y=xs[b]+m*q
                t=(y*y-x*x)//q+1
                if t>=L:break
                hits+=1
                if i>=4:
                    assert i<len(records) and t>=records[i]
                    if t==records[i] and q!=24:ties.add((i+1,q,x))
            else:
                raise AssertionError
assert not ties and starts==79852 and hits==9108163
print(576,'first roots',starts,'events',hits,'ties for k>=5 with other steps',sorted(ties)[:10],len(ties))
