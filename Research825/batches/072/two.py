"""ID 414. Exact ratio sieve and polynomial identities. Python 3 + SymPy."""
from fractions import Fraction
from math import gcd
from sympy import ZZ, symbols, expand, primerange
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub

def coeff(s):
    return [1, (2+s)*(3-2*s), 1+10*s+4*s**2-14*s**3+s**4,
            -s*(1-14*s+4*s**2+10*s**3+s**4), -s**3*(1+2*s)*(-2+3*s), -s**5]

x,s,t,a,b = symbols('x s t a b')
P = sum(c*x**(5-i) for i,c in enumerate(coeff(s)))
Q = (t**10+(2*b**2+a**2)*(3*b**2-2*a**2)*t**8
     +(b**8+10*a**2*b**6+4*a**4*b**4-14*a**6*b**2+a**8)*t**6
     -a**2*b**2*(b**8-14*a**2*b**6+4*a**4*b**4+10*a**6*b**2+a**8)*t**4
     -a**6*b**6*(b**2+2*a**2)*(-2*b**2+3*a**2)*t**2-b**10*a**10)
assert expand(Q-b**20*P.subs({x:t**2/b**4,s:a**2/b**2})) == 0
assert expand(P.subs(x,-1)-4*(s-1)**4*(s+1)) == 0

def test(r,p):
    c = [v%p for v in coeff(r*r%p)]
    X = [1,0]
    h = gf_sub(gf_pow_mod(X,p*p,c,p,ZZ),X,p,ZZ)
    return gf_gcd(c,h,p,ZZ) == [1]

good = {}
miss = Fraction(1)
for p in primerange(3,252):
    good[p] = {r for r in range(1,p) if test(r,p)}
    miss *= Fraction(p+1-len(good[p]),p+1)
assert good[19] == {2,3,6,9,10,13,16,17}
print('primes, residual proportion',len(good),miss)
assert miss < Fraction(1,10000)
def proved(a,b):
    return any(b%p and a*pow(b,-1,p)%p in R for p,R in good.items())
pairs = [(a,b) for a in range(1,257) for b in range(1,257) if a!=b and gcd(a,b)==1]
left = [(a,b) for a,b in pairs if not proved(a,b)]
print(len(pairs),len(left),left[:10])
assert len(pairs) == 39894 and not left

# Recheck the algebraic maps of Asiryan v2, Appendix A, over Q.
from sympy import cancel, Rational, rem, discriminant
z,e,f,w,Y=symbols('z e f w Y')
F=-16*z**5+48*z**4-48*z**3+16*z**2+z
F0=t**5+21*t**4+26*t**3+10*t**2+5*t+1
assert discriminant(F,z)==-2**16*43
assert cancel(z**6*F0.subs(t,1/z-1)-F)==0
u=z**2-Rational(69,196)*z-Rational(9,392)
v=-Rational(4085,2058)*z-Rational(233,1372)
assert rem(F-v*v,u,z)==0
trace=-u.coeff(z)*v.coeff(z)+2*v.subs(z,0)
norm=expand(v.subs(z,0)**2-u.coeff(z)*v.subs(z,0)*v.coeff(z)+u.subs(z,0)*v.coeff(z)**2)
assert (trace,norm)==(-Rational(139623,134456),Rational(7671,134456))
def mod3(q):
    n,d=map(int,q.as_numer_denom())
    return n*pow(d,-1,3)%3
assert [mod3(t) for t in (trace/3,norm/3,(trace**3-3*norm*trace)/27)]==[2,2,1]
zz=Y**2-16*Y**4+560*Y**6
assert rem(F.subs(z,zz)-Y**2,Y**8,Y)==0
D=(x+1)*(x+s**2)
Z=x*(s-1)**2/D
Pstar=cancel(-x**5*P.subs(x,s*s/x)/s**5)
assert expand(sum(F.coeff(z,i)*(x*(s-1)**2)**i*D**(5-i) for i in range(6))*(s+1)**2
              -(s-1)**2*D**5+(s-1)**2*P*Pstar)==0
assert expand(P-Pstar-8*(1-s*s)*x*(x+s)**3)==0
assert expand(P.subs(x,-s)+2*s**3*(s-1)**4)==0
assert expand(P.subs(x,-s*s)+4*s**5*(s-1)**4*(s+1))==0
H=16*f*f-48*(e-1)**2*f+16*e*(e-1)**3-1
G=w*w-16*f*((e-1)**3-(2*e-3)*f)
assert expand(rem(F-w*w,z*z-e*z+f,z)+H*z+G)==0
assert expand((2*f-3*(e-1)**2)**2-(e-1)**3*(5*e-9)-Rational(1,4)-H/4)==0
from itertools import product
lifts=[(E,B,W) for E,B in [(Rational(3,2),Rational(1,2)),(1,Rational(1,4)),(1,-Rational(1,4))] for W in (1,-1)]
def images(tr):
    return [A.subs(dict(zip((e,f,w),tr))) for A in (H,G)]
assert all(images(tr)==[0,0] for tr in lifts)
assert {tuple(mod3(Rational(v)) for v in tr) for tr in lifts}=={tr for tr in product(range(3),repeat=3) if all(i%3==0 for i in images(tr))}
print('Asiryan Appendix A: curve transformation, local residues, root map, two remainder equations and six lifts checked')
for E,B,W in lifts:
    he,hf=[A.subs({e:E,f:B}) for A in [H.diff(e),H.diff(f)]]
    assert mod3(hf) and mod3(Rational(W)) and mod3(E+he/hf)
assert expand(F-1+(z-1)*(2*z-1)**2*(4*z*z-4*z-1))==0
omega=cancel(zz.diff(Y)/(2*Y))
assert expand(omega-(Y-Rational(32,3)*Y**3+336*Y**5).diff(Y))==0
assert expand(rem(zz*omega,Y**6,Y)-(Y**3/3-Rational(48,5)*Y**5).diff(Y))==0
print("six differential checks and inverse primitive truncations passed")
