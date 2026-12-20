"""Audit the two logical reductions. Python 3 and SymPy."""
from sympy import symbols, expand, Poly, Rational, factorint
from itertools import product
# A generic determinant restricted to a rational span of products.
u,v,w,t=symbols('u v w t')
D=u*t-v*w
for z in [u,v,w,t]:
    # Express any one entry through the other three. The opposite product survives.
    remaining=[y for y in [u,v,w,t] if y!=z]
    for coeff in product(range(-2,3),repeat=3):
        F=D.subs(z,sum(c*y for c,y in zip(coeff,remaining)))
        assert not Poly(F,*remaining).is_zero
print('rank-three substitution checks',4*5**3)
# Nonzero rational vectors A,B are proportional iff their determinant vanishes.
# Test the rank-two obstruction via matrices with first row (1,0),(0,1).
count=0
for a,b,c,d in product(range(-4,5),repeat=4):
    assert (expand(u*(c*u+d*v)-v*(a*u+b*v))==0)==(c==b==0 and a==d)
    count+=1
print('rank-two coefficient checks',count)
# Rational exceptions: powers of 2 and 3 raised to the denominator recover exact rational values.
for a,b in product(range(-40,41),repeat=2):
    assert ((Rational(2)**a*Rational(3)**b)==1)==(a==b==0)
print('signed exponent checks',81**2)

# Optional: python3 exponents.py FC.lean challenge.lean solution.lean
import sys,re,hashlib
from pathlib import Path
if len(sys.argv)>1:
    assert len(sys.argv)==4
    files=[Path(n).read_text() for n in sys.argv[1:]]
    for t in files:print('input SHA256',hashlib.sha256(t.encode()).hexdigest())
    for name in ['four_exponentials_conjecture','two_pow_three_pow_transcendental']:
        heads=[t.split('theorem '+name+' ',1)[1].split(':=',1)[0].replace('Complex.exp','exp').strip() for t in files]
        assert heads[0]==heads[1]==heads[2]
        print('matched',name)
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',files[2])
