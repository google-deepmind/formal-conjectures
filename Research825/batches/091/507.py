"""Dyadic exterior coefficients and two exact period-three derivatives."""
from fractions import Fraction as Q
import sympy as s
def exterior(N):
    J=(N+1).bit_length()+1
    a=[[0]*(N+2) for _ in range(J+1)]
    a[1][0]=1 # normalized leading coefficient, exceptional scale
    for m in range(1,N+2):
        for j in range((m+1).bit_length()-1,0,-1):
            t=(1<<j)-1
            q=m-t
            w=(1<<(2*t-j-1)) if q==0 else a[1][q]<<(2*t-j)
            z=sum(a[j][i]*a[j][m-i] for i in range(t,m-t+1))
            a[j][m]=a[j+1][m]-(z<<(j-1))-w
    b=[Q(a[1][m],1<<(2*m-1)) for m in range(1,N+2)]
    assert b[:4]==[Q(-1,2),Q(1,8),Q(-1,4),Q(15,128)]
    return 1-sum(j*v*v for j,v in enumerate(b))

z,c,l=s.symbols('z c l')
u=z*z+c
v=u*u+c
p=s.div(v*v+c-z,u-z,z)[0]
g=c**3+2*c*c+c+1
assert s.expand(s.resultant(p,l-8*z*u*v,z)-(l*l-8*(c+2)*l+64*g)**3)==0
der=s.invert(g.diff(c),g)
a=s.rem((c+2)*der/8,g,c)
b=s.rem((a/8-g.diff(c,2)*a*a/2-s.Rational(1,64))*der,g,c)
def trace(f):
    r=s.Poly(s.rem(f,g,c),c)
    return 3*r.nth(0)-2*r.nth(1)+2*r.nth(2)

def mass(f):
    t=trace(f)
    return s.expand(3*f*f-2*t*f+t*t-trace(f*f))
h=s.Poly(mass(a)+2*mass(b),c)
lo,hi=Q(-2),Q(-1)
for _ in range(60):
    m=(lo+hi)/2
    if m*(1+m)**2+1<0: lo=m
    else: hi=m
low=sum(min(Q(q)*lo**i,Q(q)*hi**i) for (i,),q in h.terms())
outer=exterior(1024)
for name,x in [('exterior upper',outer),('period three lower',low),('boundary upper',outer-Q(7,16)-low)]:
    print('507',name,'units pi/10^8',x*10**8//1,-((-x)*10**8//1))
assert outer < Q(60330605,10**8)
assert low > Q(1799765,10**8)
assert outer-Q(7,16)-low < Q(14780839,10**8)
