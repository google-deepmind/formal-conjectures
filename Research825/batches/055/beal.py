"""ID 328. All distinct values through height 10^11, all exponents >=3."""
from math import gcd
from bisect import bisect_right

H=10**11
rep={1:[(1,3)]}
a=2
while a**3<=H:
    x=3
    while a**x<=H:
        rep.setdefault(a**x,[]).append((a,x))
        x+=1
    a+=1
values=sorted(rep)
tested=0
hits=[]
for i,u in enumerate(values):
    j=bisect_right(values,H-u)
    if i>=j:
        break
    tested+=j-i
    for v in values[i:j]:
        w=u+v
        if w in rep:
            d=gcd(u,v)
            assert d==gcd(u,w)==gcd(v,w)>1
            hits.append((u,v,w))
            for a,x in rep[u]:
                for b,y in rep[v]:
                    for c,z in rep[w]:
                        assert a**x+b**y==c**z and gcd(a,b,c)>1
assert (8,8,16) in hits and (1,1,2) not in hits
assert (2,6) in rep[64] and (4,3) in rep[64]
assert 2**3+1**3==3**2 and gcd(2,1,3)==1
assert 0**3+1**3==1**3 and gcd(0,1,1)==1
print('328 height, distinct values, candidate pairs, sums, largest sum',
      H,len(values),tested,len(hits),max(w for u,v,w in hits))
