"""Exact Pirl witness and a local interval test. SymPy 1.14, Python 3."""
from fractions import Fraction as Q
from itertools import combinations
from sympy import QQ, Poly, symbols, CRootOf

x=symbols('x')
p=Poly(5*x**4-10*x**2+1,x)
assert p.is_irreducible
K=QQ.algebraic_field(CRootOf(p.as_expr(),3))
t=K.unit
one=K.one
assert 5*t**4-10*t**2+one==K.zero
lo=Q('1.37638192047')
hi=Q('1.37638192048')
def f(t):return 5*t**4-10*t**2+1
assert f(lo)<0<f(hi) and lo>1

def sign(z):
    if not z:return 0
    a=b=0
    for v in z.to_list():
        q=Q(str(v))
        a,b=min(a*lo,a*hi)+q,max(b*lo,b*hi)+q
    assert a*b>0
    return 1 if a>0 else -1

c,s=(t*t-one)/(one+t*t),2*t/(one+t*t)
assert c*c+s*s==one
def rot(v):
    a,b=v
    return (c*a-s*b,s*a+c*b)
def norm(v):return sum((a*a for a in v),K.zero)
P=[(t,-one),(t+2*one,-one),(t+2*one,one)]
assert rot(P[0])==(t,one)
for i in range(12):P.append(rot(P[i]))
assert [rot(v) for v in P[-3:]]==P[:3]
B=norm(P[1])
assert sum(norm(v)==B for v in P)==10
assert all(sign(B-norm(v))>=0 for v in P)
gaps=[sign(norm((a-c,b-d))-4*one) for (a,b),(c,d) in combinations(P,2)]
assert len(gaps)==105 and min(gaps)==0
print(611,'pairs',len(gaps),'contacts',gaps.count(0))

# Closed rational intervals.
class I:
    def __init__(self,l,h=None):self.l,self.h=Q(l),Q(h if h is not None else l)
    def __add__(self,y):
        y=interval(y)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):
        y=interval(y)
        M=[u*v for u in (self.l,self.h) for v in (y.l,y.h)]
        return I(min(M),max(M))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=interval(y)
        assert y.l>0
        return self*I(1/y.h,1/y.l)
    def __rtruediv__(self,y):return interval(y)/self
    def mag(self):return max(abs(self.l),abs(self.h))
def interval(z):return z if isinstance(z,I) else I(z)

T=I(lo,hi)
a=I('1.70130','1.70131')
b=I('3.5213569646','3.5213569648')
assert a.l**2<(1+T*T).l<(1+T*T).h<a.h**2
assert b.l**2<(1+(T+2)*(T+2)).l<(1+(T+2)*(T+2)).h<b.h**2
U=V=I('.985','1.015')
D=4/(a*a)
F=(U*U+V*V-D)/(2*U*V)
Fx=(1-(V*V-D)/(U*U))/(2*V)
Fxx=(V*V-D)/(V*U*U*U)
Fxy=-(D+U*U+V*V)/(2*U*U*V*V)
assert ((b-3)*(b-3)+12/b).h<4
assert (a*U).h<2 and (a*U).l> b.h-2
def bound(c,x,y,root):
    r=Q(root)
    assert 0<r and r*r < 1-c.mag()**2
    return y.mag()/r+c.mag()*x.mag()**2/(r**3)
G2=bound(F,Fx,Fxx,'.90')+bound(F,Fx,Fxy,'.90')
H2=Q(0)
for i in range(-15,15):
    U=I(1+Q(i,1000),1+Q(i+1,1000))
    H=(a*U+(b*b-4)/(a*U))/(2*b)
    Hx=(a-(b*b-4)/(a*U*U))/(2*b)
    Hxx=(b*b-4)/(a*b*U*U*U)
    H2=max(H2,bound(H,Hx,Hxx,'.28'))
assert G2<4 and H2<16 and 1/hi>Q(72,100)
assert Q(2,5)*Q(72,100)-16*Q(15,1000)==Q(6,125)>0
print(611,'Hessian row bounds',4,16,'excess coefficient',Q(6,125))
