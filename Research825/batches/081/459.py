"""Coordinates (x,y) denote the physical point (x,sqrt(3)*y)."""
from fractions import Fraction as F
from math import gcd

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def mul(a,t): return a[0]*t,a[1]*t
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def norm(a): return a[0]**2+3*a[1]**2
def rot(a,c,s): return c*a[0]-3*s*a[1],s*a[0]+c*a[1]
def step(a): return rot(a,F(1,2),F(1,2))
def edges(P): return list(zip(P,P[1:]+P[:1]))
def on(z,P):
    for a,b in edges(P):
        if det(sub(z,a),sub(b,a))==0 and all(min(u,v)<=w<=max(u,v) for u,v,w in zip(a,b,z)):
            return True
    return False
def cross(P,Q):
    # A single transverse segment-system solution suffices, endpoints allowed.
    for a,b in edges(P):
        u=sub(b,a)
        for g,h in edges(Q):
            v=sub(h,g)
            D=det(u,v)
            if D:
                t=det(sub(g,a),v)/D
                w=det(sub(g,a),u)/D
                if 0<=t<=1 and 0<=w<=1:
                    return add(a,mul(u,t))
    raise AssertionError
P=[(F(3),F(0)),(F(3,2),F(1,2))]
for _ in range(10): P.append(step(P[-2]))
assert all(step(a)==P[(i+2)%12] for i,a in enumerate(P))
J=[(F(2),F(0))]+P[1:]
assert all(det(a,b)>0 for a,b in edges(J))
assert not on((F(-2),F(0)),J)
hist={}
for p in range(1,13):
    for q in range(1,13):
        if gcd(p,q)!=1: continue
        t=F(p,q)
        c,s=(1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t)
        a=cross(P,[rot(v,c,s) for v in P])
        b=rot(a,c,-s)
        assert on(a,P) and on(b,P)
        good=0
        for j in range(6):
            u,v=mul(a,-1),mul(b,-1)
            assert add(a,u)==add(b,v)
            assert norm(sub(a,u))==norm(sub(b,v))
            assert len({a,b,u,v})==4
            assert norm(sub(a,b))==3*t*t*norm(sub(b,u))
            good+=all(on(z,J) for z in [a,b,u,v])
            a,b=step(a),step(b)
        assert good>=2
        hist[good]=hist.get(good,0)+1
print("459 ratios, surviving labelled rotations",sum(hist.values()), sorted(hist.items()))
