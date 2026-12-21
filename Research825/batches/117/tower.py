from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'116'))
from bounds import *
T2=exp(mul(L,pi))
T3=exp(mul(L,T2))
# Avoid computing exp(Y) or materializing its integer part.
Y=mul(L,T3)
d=add(mul(const(2),log(const(2))),log(div(const(5),2)))
a=Y[0]//d[1]
assert a==Y[1]//d[0] and a>=0
mant=exp(sub(Y,mul(const(a),d)))
assert D<mant[0]<=mant[1]<10*D

def gap(i,x,H=10**22):
    # Two strict Farey neighbours around the entire enclosure.
    from fractions import Fraction as Q
    lo,hi=Q(x[0],D),Q(x[1],D)
    v=(lo+hi)/2
    # Euclidean continued fraction, including the initial floor for negative x.
    j,k=0,1
    m,n=1,0
    while True:
        t=v.numerator//v.denominator
        if k+t*n>H: break
        j,k,m,n=m,n,j+t*m,k+t*n
        v=1/(v-t)
    c=(H-k)//n
    p,q=sorted([Q(m,n),Q(j+c*m,k+c*n)])
    assert p<lo<=hi<q and p.denominator<=H and q.denominator<=H
    assert q.numerator*p.denominator-p.numerator*q.denominator==1
    assert p.denominator+q.denominator>H
    print(i,'Farey interval',p,q)
