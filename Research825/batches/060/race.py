"""354. Modulus audit and exact phase-polynomial tests."""
from math import gcd,comb
from fractions import Fraction as F
from collections import Counter
import itertools

triples=0
for q in range(3,201):
    units=[i for i in range(q) if gcd(i,q)==1]
    sq=Counter(i*i%q for i in units)
    assert len(set(sq.values()))==1
    assert len(sq)<len(units)
    for a,b in itertools.product(sq,set(units)-set(sq)):
        assert sq[a]-sq[b]==sq[1]>0
        triples+=1
print('354 canonical triples q=3..200',triples)

def mult(u,v):
    w=Counter()
    for i,x in u.items():
        for j,y in v.items():
            w[i+j]+=x*y
    return w

def cos(k):
    return {-k:F(1,2),k:F(1,2)}

def check(k,f):
    # Z=1+6/5 cos(t)+1/10 cos(ft)
    Z={0:1,**{j:F(6,5)*c for j,c in cos(1).items()},**{j:F(1,10)*c for j,c in cos(f).items()}}
    w=Counter({0:1})
    for i in range(k):
        w=mult(w,{0:1,1:F(-1,2),-1:F(-1,2)})
    assert w[0]==F(comb(2*k,k),2**k)
    assert mult(w,cos(1))[0]==-w[0]*F(k,k+1)
    tilted=mult(w,Z)
    mean=tilted[0]/w[0]
    assert mean==1-F(6*k,5*(k+1))
    v=mult(Z,Z)[0]-1
    assert v==F(29,40)
    return 1/(1+v),mean,tilted[0]**2/mult(tilted,tilted)[0]
for k in range(1,26):
    for f in (k+1,k+3,2*k+1):
        check(k,f)
lo,mean,loss=check(8,11)
assert lo>F(1,2) and mean<0 and loss>0
print("354 toy model, lead lower bound, tilted mean, loss lower bound",lo,mean,loss)
# On [3pi/8,7pi/8] cos ranges inside [-.93,.4].
assert (4*F(93,100)**2-2)**2>2 and (2-4*F(2,5)**2)**2<2
assert all(F(1,16)+x+2*x*x-1<0 for x in (F(-93,100),F(2,5)))
