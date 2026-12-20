"""Exact check of Trump's geometry as reconstructed by Ellsworth and jlevy/squares."""
from sympy import QQ, Poly, symbols, CRootOf
from itertools import combinations,product
from fractions import Fraction as F

x=symbols('x')
p=Poly(5*x**8-10*x**7-2*x**6+14*x**5+12*x**4-6*x**3+2*x**2+2*x-1,x)
assert p.is_irreducible and p.count_roots(QQ(36,100),QQ(37,100))==1
K=QQ.algebraic_field(CRootOf(p.as_expr(),0))
# K is used as an abstract quotient by p. Sign is evaluated at our chosen embedding.
u=K.unit
one=K.one
def rat(z):return K.convert(z)
assert 5*u**8-10*u**7-2*u**6+14*u**5+12*u**4-6*u**3+2*u**2+2*u-one==K.zero
lo,hi=F(36,100),F(37,100)
def f(z):
    r=0
    for n in p.all_coeffs():r=r*z+int(n)
    return r
assert f(lo)<0<f(hi)
for _ in range(160):
    m=(lo+hi)/2
    if f(m)<0:lo=m
    else:hi=m
def sign(z):
    if not z:return 0
    a=b=0
    for q in z.to_list():
        q=F(str(q))
        a,b=min(a*lo,a*hi)+q,max(b*lo,b*hi)+q
    assert a*b>0
    return 1 if a>0 else -1

c=(one-u*u)/(one+u*u)
s=2*u/(one+u*u)
L=(6*u+rat(4))/(one+2*u-u*u)
assert c*c+s*s==one
assert sign(L-rat(QQ(38770835900228141773,10**19)))==1
assert sign(L-rat(QQ(38770835900228141774,10**19)))==-1
poly=[1,-20,178,-842,1923,-496,-6754,12420,-6865]
r=K.zero
for a in poly:r=r*L+rat(a)
assert not r

# Store lower-left corners and two local edge directions.
A=((one,K.zero),(K.zero,one))
B=((c,s),(-s,c))
h=one-(L-rat(3))*c
a=((one+h)*c-one)/s
b=c-s
d=(L-one-(rat(3)+a)*c)/s-h
e=one+(rat(2)-(L-rat(2))*s)/c
z=K.zero
S=[((t,v),A) for t,v in [(z,z),(L-one,z),(e,L-one),(z,L-one),(one,L-one),(z,L-rat(2))]]
for t,v in [(z,z),(a,-one),(one,b),(one+a,b-one),(rat(2)+a,-d)]:
    S.append(((one+c*t-s*(v-h),one+s*t+c*(v-h)),B))
def corners(o,U):
    return [tuple(o[k]+i*U[0][k]+j*U[1][k] for k in (0,1))
            for i,j in product(range(2),repeat=2)]
def sep(P,Q,w):
    return all(sign((x-a)*w[0]+(y-b)*w[1])>=0 for x,y in P for a,b in Q)
for o,U in S:
    for v in corners(o,U):
        for t in v:assert sign(t)>=0 and sign(L-t)>=0
pairs=0
for (o,U),(q,V) in combinations(S,2):
    P,Q=corners(o,U),corners(q,V)
    assert any(sep(P,Q,w) or sep(Q,P,w) for w in U+V)
    pairs+=1
assert pairs==55
print(608,'degree',p.degree(),'pairs',pairs,'corners',len(S)*4)
