"""ID 490. Exact checks in polynomial rings over the integers. SymPy 1.14."""
from sympy import symbols, Poly, ZZ

p,s,u,F,J,w,L,M=symbols('p s u F J w L M')
x=s**2+u**3+p**2*F
H=x**2*F-(1+2*s*x)*J-p**2*J**2-p*u
D={u:-p**2,s:-3*p**2*x*u**2,F:(6*s*x+3)*u**2,J:3*x**2*u**2}
def deriv(f):
    return sum(f.diff(a)*da for a,da in D.items())
def check(f):
    assert Poly(f,p,s,u,F,J,w,L,M,domain=ZZ).is_zero
check(deriv(x))
check(deriv(H)-p**3)
# Undo the linear coordinate change over the exceptional fibre.
X=s**2+u**3
f=4*s**2*L+(1+2*s*X)*M
j=-(1-2*s*X)*L+X**2*M
check(X**2*f-(1+2*s*X)*j-L)
check((1-2*s*X)*f+4*s**2*j-M)
Q=2*X*f**2-2*s*f*j-j**2
B=H.subs({F:f,J:j})
check(B-L+p*u-p**2*Q-p**4*f**3)
C=Q.subs(L,0)
Q1=(Q-C).expand().coeff(L,1)+L*Q.expand().coeff(L,2)
check(Q-C-L*Q1)
root=p*u-p**2*C
check(B.subs(L,root)-p**3*((u-p*C)*Q1.subs(L,root)+p*f.subs(L,root)**3))
h=u-p*Q-p**3*f**3-p**2*w
e=-w-p*f**3-Q1*h
check(p**3*e-(L-root)-(p**2*Q1-1)*(B+p**3*w))
print('490 eight cylinder identities over ZZ passed')
