"""Extend the audited period-three calculation to 12 coefficients."""
from pathlib import Path
import runpy
r=runpy.run_path(str(Path(__file__).with_name('507.py')))
s,c,g,der,mass,outer,Q=[r[k] for k in ('s','c','g','der','mass','outer','Q')]
def red(f):return s.rem(f,g,c,domain=s.QQ)
A=[c]
H=0
for k in range(1,13):
    B=sum(A[i]*A[k-i] for i in range(1,k))
    C=sum(A[i]*A[j]*A[k-i-j] for i in range(1,k) for j in range(1,k-i))
    a=red(der*((A[k-1]+2*int(k==1))/8-s.Rational(int(k==2),64)-(3*c+2)*B-C))
    if k<=2:assert a==r['ab'[k-1]]
    A.append(a)
    H+=k*mass(a)
lo,hi=Q(-2),Q(-1)
for _ in range(144):
    m=(lo+hi)/2
    if m*(1+m)**2+1<0: lo=m
    else: hi=m
low=sum(min(Q(q)*lo**i,Q(q)*hi**i) for (i,),q in s.Poly(H,c).terms())
outer=r['exterior'](2048)
assert outer<r['outer']
print('2048 exterior upper in units pi/10^12',1+outer*10**12//1)
U=outer-Q(7,16)-low
assert low>r['low']
print('period three lower in units pi/10^12',low*10**12//1)
print('boundary upper in units pi/10^12',1+U*10**12//1)
