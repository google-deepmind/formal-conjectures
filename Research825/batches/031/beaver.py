"""ID 204. Exact finite orbit test and witnesses for a semilinear obstruction."""
from math import gcd,lcm
from fractions import Fraction as F
from itertools import product

def step(a,b,c):
    return (2*a+1,b-a) if c=="L" else (a-b,4*b+2)
def run(a,b,w):
    for c in w:
        a,b=step(a,b,c)
    return a,b

a,b=1,2
for i in range(50001):
    assert a!=b and a*b>0
    if i<50000:
        a,b=step(a,b,"L" if a<b else "R")
print("204 index, bit lengths, residues mod 1000003",i,a.bit_length(),b.bit_length(),a%1000003,b%1000003)

def lift(a,b,n):
    M=lcm(*range(1,n+1))
    k=M
    for _ in range(M.bit_length()+2):
        j=M+(pow(2,k+1,M)*(a+1)-(a+b+2))%M
        if j==k: return k
        k=j
    raise ArithmeticError
N=128
M=lcm(*range(1,N+1))
for w in product("LR",repeat=7):
    x,y=run(1,2,w)
    k=lift(x,y,N)
    assert (pow(2,k+1,M)*(x+1)-x-y-2-k)%M==0
print("204 modular tests",2**7,M)

# Find a narrow prefix inside the slope interval (3/8,5/13).
def inverse(t,w):
    for c in reversed(w):
        t=t/2 if c=="L" else (1+3*t)/(2+2*t)
    return t
def difference(x,y,w):
    a,b=run(x,y,w)
    return a-b
def bezout(a,b):
    if b==0: return (1,0)
    x,y=bezout(b,a%b)
    return y,x-(a//b)*y

# Modulus 12 alone suffices here. Search a small compatible final run.
for h in range(1,30):
    t=F(19,50)
    w=""
    for _ in range(h):
        w+="L" if t<F(1,2) else "R"
        t=2*t if t<F(1,2) else (2*t-1)/(3-2*t)
    if F(3,8)<inverse(F(0),w)<inverse(F(1),w)<F(5,13): break
k=next(k for k in range(1,100) if difference(1,2,w+"L"*k)%12==0)
z=w+"L"*k
d=difference(1,2,z)
u=difference(2,2,z)-d
v=d-difference(1,3,z)
assert gcd(u,v)==1 and u>0 and v>0
s,t=bezout(u,v)
a,b=1-s*d,2+t*d
assert difference(a,b,z)==0
while a<=0 or b<=0 or not F(3,8)<F(a,a+b)<F(5,13):
    a+=12*v
    b+=12*u
assert (a%12,b%12)==(1,2)
print("204 constructed start, prefix, final run",a,b,w,k)
for c in z:
    assert min(a,b)>0 and (a<b if c=="L" else a>b)
    a,b=step(a,b,c)
assert a==b>0
print("204 constructed diagonal",a)
