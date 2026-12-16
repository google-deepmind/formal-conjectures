"""ID 338. Exact finite audit of the real-order transfer."""
from fractions import Fraction as F

def h(u):
    v=max(F(0),min(F(1),u-1))
    return v**3*(10-15*v+6*v**2)

def chi(u):
    return h(2*u)-h(u)

for i in range(1,4097):
    u=F(i,4096)
    weights=[chi(u*2**j) for j in range(13)]
    assert sum(weights)==1 and min(weights)>=0
    assert sum(w>0 for w in weights)<=2
    assert chi(2*u*2**12)==0
assert chi(F(0))==0

ps=sorted({F(n,d) for d in range(1,33) for n in range(d+1,161)})
gaps=[F(1,10**18),F(1,7),F(2)]
cases=0
for p in ps:
    q=max(p,p/(p-1))
    crit=max(0,3*abs(F(1,2)-1/p)-F(1,2))
    t=max(F(0),1-3/q)
    assert crit==t
    if q<=3:
        u=3-6/q
        assert 0<=u<=1 and 1/q==(1-u)/2+u/3
    else:
        assert 0<t<1 and 1/q==(1-t)/3
    for gap in gaps:
        delta=crit+gap
        s=min(F(1,2),gap/2)
        assert 0<s<1 and delta-(t+(1-t)*s)>=gap/2
        cases+=1
    assert crit-(t+(1-t)*F(1,100000))<0
print("338 dyadic partition, distinct exponents, strict tests",4096,len(ps),cases)
