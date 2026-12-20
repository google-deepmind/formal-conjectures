"""Bidwell layout. Rounded centres and half-angle tangents adapted from the
Kleddamag rational witness in jlevy/squares exp-235. All checks exact."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

poly = [4775,-190430,3501307,-39318012,300416928,-1640654808,
        6502333062,-18310153596,32970034584,-18522084588,-93528282146,
        350268230564,-662986732745,808819596154,-660388959899,358189195800,
        -126167814419,26662976550,-2631254953]
def value(z):
    r=0
    for v in poly:r=r*z+v
    return r
# Descartes after x=(a+b*t)/(1+t)
a,b=F('4.675530'), F('4.675531')
d=len(poly)-1
C=[0]*(d+1)
for k,c in enumerate(reversed(poly)):
    for i in range(k+1):
        for j in range(d-k+1):
            C[i+j]+=c*comb(k,i)*a**(k-i)*b**i*comb(d-k,j)
assert all(C)
assert sum(x*y<0 for x,y in zip(C,C[1:]))==1
lo=F('4.6755300936045509516341112704831466')
hi=lo+F(1,10**34)
assert a<lo<hi<b and value(lo)*value(hi)<0

r=362043893314323383
D=[
(500000000000000005,500000000000000005,0),
(4175530093604550995,500000000000000005,0),
(1500000000000000016,500000000000000005,0),
(3175530093604550984,500000000000000005,0),
(500000000000000005,1500000000000000016,0),
(4175530093604550995,1500000000000000016,0),
(500000000000000005,4175530093604550995,0),
(4175530093604550995,4175530093604550995,0),
(704202155657517567,2704202155657517588,r),
(1436043493998224828,3388043433263362956,r),
(1556737163170879190,2112935871840351908,r),
(2288578501511586451,2796777149446197276,r),
(2295286446181523382,1426683547666739327,r),
(3027127784522230643,2110524825272584695,r),
(2347324826510285121,4175530093604550995,0),
(3245073712656966106,3372493861493853562,-330948674722739910),
(4175530093604550995,2613460132512564073,0)]
L=F('4.675530093604551')
assert hi<L<lo+F(5,10**17)
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def radius(U,w):return sum(abs(dot(z,w)) for z in U)/2
P=[]
for triple in D:
    x,y,t=[F(v,10**18) for v in triple]
    c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
    assert c*c+s*s==1
    U=((c,s),(-s,c))
    for z in (x,y):assert (abs(c)+abs(s))/2<min(z,L-z)
    P.append(((x,y),U))
gaps=[]
for ((x,y),U),((u,v),V) in combinations(P,2):
    gaps.append(max(abs(dot((x-u,y-v),w))-radius(U,w)-radius(V,w) for w in U+V))
assert len(gaps)==136 and min(gaps)>0
print(609,'degree',d,'pairs',len(gaps),'gap floor in 1e-20 units',min(gaps)*10**20//1)
