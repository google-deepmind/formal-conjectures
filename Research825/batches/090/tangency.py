"""One-variable tangency check for 504, dyadic root bracketing."""
from fractions import Fraction as Q
def root(d):
    def u(t):return 1-t/(d*d*(1+t))
    def lhs(t):return d*d*(1+t)**2*u(t)**(d+1)*t**(d-1)
    def rho(t):return (1+t)*u(t)**d
    l,h=Q(0),Q(1)
    assert lhs(l)<1<lhs(h)
    for _ in range(48):
        t=(l+h)/2
        if lhs(t)>1:h=t
        else:l=t
    assert lhs(l)<=1<=lhs(h)
    a,b=rho(l),rho(h)
    assert 1<a<b<2 and b-a<=Q(1,2**48)
    return int(a*10**12),int(b*10**12)+1
for d in [*range(3,22,2),51,101,501,1001]:
    print('504 rho times 10^12',d,*root(d))
