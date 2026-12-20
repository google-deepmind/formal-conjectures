from math import gcd,isqrt
from collections import Counter
from array import array
N=10**7
s=array('I',range(N+1))
for p in range(2,isqrt(N)+1):
    if s[p]==p:
        for i in range(p*p,N+1,p):
            if s[i]==i:s[i]=p
def fac(n):
    while n>1:
        yield s[n]
        n//=s[n]
def test(n,x):
    r=5*x-n
    g=gcd(r,n*x)
    R=r//g
    B=n*x//g
    # y,z are given in either order. The first x must be minimal.
    if R==1:
        return 2*B,2*B
    D={1:(1,1)}
    for p,e in (Counter(fac(n))+Counter(fac(x))-Counter(fac(g))).items():
        E=D.copy()
        for u,(a,b) in D.items():
            for j in range(1,e+1):
                E.setdefault(u*pow(p,j,R)%R,(a*p**j,b))
                E.setdefault(u*pow(p,-j,R)%R,(a,b*p**j))
        D=E
    if R-1 in D:
        a,b=D[R-1]
        k=B//(a*b)
        t=(a+b)//R
        assert B==a*b*k and R*t==a+b
        return b*k*t,a*k*t
counts=Counter()
records=[]
for n in range(6,N+1,5):
    x=(n+4)//5
    if any(p%4!=1 for p in fac(n)) or any(p%4!=1 for p in fac(x)):continue
    assert test(n,x) is None
    j=1
    while not (pair:=test(n,x+j)):
        j+=1
        assert x+j<=3*n//5
    y,z=pair
    w=x+j
    assert w<=min(y,z) and 5*w*y*z==n*(w*y+w*z+y*z)
    if j not in counts:records.append((n,j,w,y,z))
    counts[j]+=1
print(595,N,sorted(counts.items()),records)
# Independently enumerate divisor pairs of B^2 instead of residues at the record.
n=1953001
for j in range(8):
    x=n//5+1+j
    g=gcd(n*x,5*x-n)
    R,B=(5*x-n)//g,n*x//g
    ds=[1]
    for p,e in (Counter(fac(n))+Counter(fac(x))-Counter(fac(g))).items():
        ds=[d*p**i for d in ds for i in range(2*e+1)]
    pairs=[]
    for d in ds:
        h=B*B//d
        if d<=h and (d+B)%R==0 and (h+B)%R==0:
            pairs.append(((d+B)//R,(h+B)//R))
    assert bool(pairs)==(j==7)
    print(595,n,j,len(pairs))
