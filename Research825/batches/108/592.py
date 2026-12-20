from math import prod
from itertools import product
from sympy import Poly, symbols, ZZ
X=symbols('X')
P=lambda x:Poly(x,X,domain=ZZ)
def norm(f):return int(sum(map(abs,f.all_coeffs())))
def roots(f):
    return {int(i) for i in f.ground_roots() if i.is_Integer} if f else set()
def step(u,v,op):
    w=[u+v,u-v,u*v][op]
    if not w:return w
    new=roots(w)-roots(u)-roots(v)
    if op==2:assert not new
    else:
        d=u.gcd(v)
        cap=norm(u.exquo(d))+norm(v.exquo(d))
        assert prod(max(1,abs(j)) for j in new)<=cap
    return w
ctx={P(1),P(X)}
for i in range(3):
    prev=ctx.copy()
    ctx.update(step(u,v,t) for u,v,t in product(prev,prev,range(3)))
    print(592,i+1,len(ctx),max(map(lambda f:len(roots(f)),ctx)))
f=P(1)
for j in range(1,17):
    d=f**2
    g=step(d*P(X),d*P(j),1)
    assert roots(g)==set(range(1,j+1))
    f*=P(X-j)
print(592,'common factor tests',j)
