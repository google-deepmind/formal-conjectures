"""Exact checks for the external Smale construction. Python with SymPy."""
import sympy as s
I=s.I
a=s.Rational(1,32)
z0=1+a+2*I
T=64*I/(1+64*I)
norm2=lambda v:s.simplify(s.expand_complex(v*s.conjugate(v)))
slack=s.expand(4097-norm2(z0**4+64*I))
assert slack>0 and norm2(T)<1
assert s.simplify((1-z0)*(1-T)+a)==0
beta=s.simplify(1+5*T*(z0-1))
assert beta==1+10*I
t,u,z=s.symbols('t u z')
w=1+t*u
r=1-t**2
D=s.expand((w-r)*(1-r*w)+(1-r**2)*(-a+beta*t*u))
assert s.expand(D.coeff(t,2)+u**2+2*a)==0
assert s.expand(D.coeff(t,3)-2*beta*u)==0
assert 2*s.re(beta)+2*a==s.Rational(33,16)
for n in range(1,17):
    qpower=s.expand((z**4+64*I)**(2*n))/4097**n
    primitive=s.integrate(qpower,z)
    anchored=primitive-primitive.subs(z,z0)
    assert s.expand(s.diff(anchored,z)-qpower)==0
    assert s.expand(anchored.subs(z,z0))==0
    assert s.degree(anchored,z)==8*n+1
print("512 interior slack",slack,"disk root norm-square gain",2*s.re(beta)+2*a,"anchored primitives",16)
