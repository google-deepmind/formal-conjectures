"""ID 569. Rational intervals for two independent series and a modular derivative."""
from fractions import Fraction as F
from math import factorial as fac

B=[F(1),F(1,6),F(-1,30),F(1,42),F(-1,30),F(5,66),F(-691,2730)]
C=1024*sum((-1)**(j+1)*B[j]*B[6-j]/(fac(2*j)*fac(12-2*j)) for j in range(7))
assert C==F(1453,425675250)

def arctan(x):
    s=sum(F((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(60))
    return s,s+F(1,121*x**121)
a,b=arctan(5)
c,d=arctan(239)
S=10**72
def down(x): return F((x*S)//1,S)
def up(x): return -down(-x)
lo,hi=down(16*a-4*d),up(16*b-4*c)
assert 3<lo<hi<4
def expbound(t):
    x=F(1)
    for k in range(120,0,-1):
        x=1+t*x/k
    return x
l=down(1/(expbound(2*hi)+2*(2*hi)**121/fac(121)))
u=up(1/expbound(2*lo))
assert 0<l<u<F(1,500)

def bounds(j):
    def series(q):
        return sum(F(sum(d**11 for d in range(1,n+1) if n%d==0)*n**j,n**11)*q**n
                   for n in range(1,33))
    return down(series(l)),up(series(u)+2*33**13*u**33)
L,H=bounds(0)
a,b=bounds(11)
c,d=bounds(12)
r=F(65520,691)
A,B=1+r*a,1+r*b
U,V=r*c,r*d
assert max(lo,3*A/V)<min(hi,3*B/U)
z0=C*(3*A/V)**11-2*H
z1=C*(3*B/U)**11-2*L
K=205
row=[F(1,n**11) for n in range(1,K+1)]
eta=0
for k in range(K):
    eta+=row[0]/2**(k+1)
    row=[x-y for x,y in zip(row,row[1:])]
e0=eta*F(1024,1023)
e1=e0+F(1024,1023*2**K)
assert max(z0,e0)<min(z1,e1)
assert max(z1,e1)-min(z0,e0)<F(1,10**60)
assert (z0*10**60)//1==(z1*10**60)//1==(e0*10**60)//1==(e1*10**60)//1
print(569,'constant',C,'common floor scaled by 10^60',(z0*10**60)//1)
