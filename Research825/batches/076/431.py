"""Cookson finite sums using integer intervals scaled by S, no floats."""
from fractions import Fraction
from math import factorial
S = 10**120
N = 10000
def trig(parity):
    def partial(n):
        return sum(Fraction((-1)**j, factorial(2*j+parity)) for j in range(n))
    # Alternating Taylor series at 1, ending negative or positive.
    return int(S*partial(44)), int(S*partial(45))+1
def mul(x,y):
    v=[a*b for a in x for b in y]
    return min(v)//S, -(-max(v)//S)
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def neg(x):
    return -x[1],-x[0]
def term(m,t):
    lo,hi=mul(t,t)
    assert 0<lo<=hi
    return S*S//(m**3*hi),-(-(S*S)//(m**3*lo))
s,c=(0,0),(S,S)
u,v=trig(1),trig(0)
F=C=E=(0,0)
# Re-anchor by binary doubling and addition for logarithmic error growth.
def angle(n):
    if n==0: return (0,0),(S,S)
    s,c=angle(n//2)
    s,c=add(mul(s,c),mul(s,c)),add(mul(c,c),neg(mul(s,s)))
    if n%2: s,c=add(mul(s,v),mul(c,u)),add(mul(c,v),neg(mul(s,u)))
    return s,c
for m in range(1,N+1):
    s,c=angle(m)
    f=term(m,s)
    g=term(m,c)
    e=term(2*m,angle(2*m)[0])
    diff=add(tuple(32*j for j in e),neg(f))
    assert max(g[0],diff[0])<=min(g[1],diff[1])
    F,C,E=add(F,f),add(C,g),add(E,e)
D=add(tuple(32*j for j in E),neg(F))
assert max(C[0],D[0])<=min(C[1],D[1])
for label,t in [('Flint',F),('Cookson',C),('even Flint',E)]:
    lo,hi=(x//10**100 for x in t)
    assert lo==hi
    print('431',label,'terms',N,'floor(10^20 * partial sum)',lo)
