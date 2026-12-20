"""Finite tests for local ID 496. All offsets are residues mod m."""
from itertools import product
from math import gcd

def span(m, steps):
    path=[0]
    for s in steps:
        if s in path:
            continue
        chunk=path
        hop=(chunk[-1]+s)%m
        path=chunk[:]
        i=hop
        while i not in chunk:
            path.extend((x+i)%m for x in chunk)
            i=(i+hop)%m
    assert len(set(path))==len(path)==m//gcd(m,*steps)
    assert all((b-a)%m in steps for a,b in zip(path,path[1:]))
    return path

def tile(m, fixed, exits, start):
    h=sum(fixed)
    path=span(m,[(h+s)%m for s in exits])
    assert len(path)==m
    out=[]
    for a in path:
        x=(a+start)%m
        out.append((0,x))
        for i,s in enumerate(fixed,1):
            x=(x+s)%m
            out.append((i,x))
    assert len(set(out))==m*(1+len(fixed))
    for (i,x),(j,y) in zip(out,out[1:]):
        assert j==(i+1)%(1+len(fixed))
        assert (y-x)%m in (exits if j==0 else [fixed[i]%m])
    return out

n=k=0
for m in range(2,13):
    for mask in range(1,1<<m):
        steps=[j for j in range(m) if (mask>>j)&1]
        span(m,steps)
        n+=1
        if gcd(m,*steps)==1:
            tile(m,[3,-2],[(s-1)%m for s in steps],m-1)
            k+=1
special=[0,6,10,15]
assert all(gcd(30,x-y)>1 for x,y in product(special,repeat=2))
assert len(tile(30,[0],special,7))==60
# The rank-three obstruction is a six-cube. The quotient vertex
# records three pairwise parities, the fiber the three first bits.
def split(v):
    x=sum(((v>>(2*i))&1)<<i for i in range(3))
    y=sum(((v>>(2*i+1))&1)<<i for i in range(3))
    return x^y,x
assert len({split(v) for v in range(64)})==64
for v in range(64):
    a,x=split(v)
    assert {split(v^(1<<j)) for j in range(6)}=={
        (a^(1<<i),x^s) for i in range(3) for s in (0,1<<i)}
gray=[v^(v>>1) for v in range(64)]
assert len(set(gray))==64 and all((x^y).bit_count()==1 for x,y in zip(gray,gray[1:]))
print('496 cyclic step sets',n,'full three-orbit lifts',k,'special pair size 60, cube size',len(gray))
