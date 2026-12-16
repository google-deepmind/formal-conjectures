"""ID 124. Enumerate labelled toroidal boards and affine symmetry orbits."""
from math import gcd

def boards(n):
    def rec(t,Y,U,V):
        x=len(t)
        if x==n:
            yield t
        for y in range(n):
            a,b,c=1<<y,1<<((x+y)%n),1<<((x-y)%n)
            if not (a&Y or b&U or c&V):
                yield from rec(t+(y,),Y|a,U|b,V|c)
    yield from rec((),0,0,0)

def orbit(t):
    n=len(t)
    for u in range(1,n):
        if gcd(u,n)!=1: continue
        for v in (u,-u):
            for a,b,c,d in ((u,0,0,v),(0,u,v,0),(u,u,v,-v),(u,-u,v,v)):
                r=[None]*n
                for x,y in enumerate(t):
                    r[(a*x+b*y)%n]=(c*x+d*y)%n
                assert None not in r
                for j in range(n):
                    s=tuple((y+j)%n for y in r)
                    for i in range(n):
                        yield s[i:]+s[:i]

for n in (5,7,11,13):
    B=set(boards(n))
    count=0
    size=8*n*n*sum(gcd(i,n)==1 for i in range(n))
    left=B.copy()
    sizes=[]
    while left:
        t=min(left)
        O=set(orbit(t))
        assert O<=left and size%len(O)==0
        left-=O
        sizes.append(len(O))
    print("124 n, labelled, group, orbit sizes",n,len(B),size,sizes)
    assert sum(sizes)==len(B)
# CRT family invariant under sign reversal on the component modulo 5.
def crt(a,b):
    return (a+5*((b-a)*3%7))%35
B=list(boards(7))
for first in B:
    for second in B:
        for third in B:
            choices=(first,second,third,third,second)
            f=[crt(2*(x%5),choices[x%5][x%7]) for x in range(35)]
            assert all(len({(v+s*x)%35 for x,v in enumerate(f)})==35 for s in (-1,0,1))
            assert all(f[29*x%35]==29*v%35 for x,v in enumerate(f))
print('124 symmetric CRT boards at 35',len(B)**3)
