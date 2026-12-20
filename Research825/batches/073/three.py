"""ID 415. Python 3 + SymPy. A=a^2, B=b^2, C=c^2."""
from math import gcd
from sympy import symbols, expand, factor, Poly, ZZ

def coeff(A,B,C):
    return [1,6*C-2*A-2*B,C*C+B*B+A*A+4*A*C+4*B*C-12*B*A,
            6*A*A*C+6*C*B*B-8*A*B*C-2*C*C*A-2*C*C*B-2*A*A*B-2*B*B*A,
            4*C*B*B*A+4*A*A*C*B-12*C*C*A*B+C*C*A*A+C*C*B*B+A*A*B*B,
            6*A*A*C*B*B-2*C*C*A*A*B-2*C*C*A*B*B,C*C*A*A*B*B]

x,A,B,C,z = symbols('x A B C z')
H = sum(c*x**(6-i) for i,c in enumerate(coeff(A,B,C)))
from sympy import primerange
assert expand(H.subs(x,A)+16*A**3*(A**2-B*C)*(B-C)) == 0
assert expand(H.subs(x,B)+16*B**3*(B**2-A*C)*(A-C)) == 0
assert expand(H.subs(x,-C)+4*C**2*(A-C)**2*(B-C)**2) == 0

def f(s,y):
    return y**3+(6-2*s)*y**2+(s*s+4*s-16)*y+6*s*s-32

s = z+1/z
assert expand(H.subs({A:z,B:1/z,C:1})-x**3*f(s,x+1/x)) == 0
assert expand(f(s,2)*f(s,-2)-32*(s-2)**3*(s+2)) == 0

good = {}
for p in primerange(3,152):
    roots = {s for s in range(p) for y in range(p) if f(s,y)%p == 0}
    good[p] = {d for d in range(1,p) if (d*d+pow(d,-2,p))%p not in roots}
assert good[17] == {3,6,11,14}
def certified(m,n):
    return any(n%p and m*pow(n,-1,p)%p in R for p,R in good.items())
tested = direct = 0
for m in range(2,1025):
    for n in range(1,m):
        if gcd(m,n)!=1:
            continue
        tested += 1
        if not certified(m,n):
            direct += 1
            q = Poly.from_list(coeff(m**4,n**4,(m*n)**2),x,domain=ZZ)
            assert q.is_irreducible, (m,n)
print("primitive square-ratio pairs up to 1024, direct fallbacks:",tested,direct)
from sympy import discriminant
assert expand(discriminant(f(z,x),z)+64*(x-3)*(x+2)**2)==0
u=symbols('u')
L=u**3+u**2+u*z-7*u-3*z+1
assert expand(f(z,3-u*u)-L*L.subs(u,-u))==0
assert expand(L.subs(u,3))==16
assert expand(L-(u-3)*(z-2)-(u+1)*(u*u-5))==0
assert expand(L-(u-3)*(z+2)-(u-1)*(u*u+2*u-7))==0
print("rational-root parametrization and both square conditions verified")
