"""ID 285. Exact polarization bound and independent chamber integration."""
from fractions import Fraction as F
from collections import Counter
from itertools import product, permutations, combinations
from math import factorial as fac

E=[(1,0,0),(0,1,0),(0,0,1)]
support=E+[(2,-1,0),(0,2,-1),(2,0,-1),(0,0,3),(3,-1,-1),(0,-3,2),
           (1,-3,1),(3,-2,0),(0,1,-4),(-1,0,4),(0,3,2),(2,2,-1),
           (5,-1,-1),(1,-4,2),(-2,4,-1),(6,-1,-2),(-6,2,1),(-2,-3,2),
           (0,-2,5),(-2,0,5),(4,1,-2)]
coeffs=[10000]*3+[-1993,-3195,-2305,-1070,1416,1108,810,100,273,350,-193,
                  464,-426,-650,-66,197,162,-205,-171,-168,124]
def certificate(S,C):
    f={tuple(s*i for i in v):w for s in (-1,1) for v,w in zip(S,C)}
    assert len(f)==2*len(S)==2*len(C)
    a=Counter()
    hits=set()
    for u,v,w in product(f,repeat=3):
        h=tuple(sum(t) for t in zip(u,v,w))
        a[h]+=f[u]*f[v]*f[w]
        if h==(1,1,1):
            hits.add((u,v,w))
    assert hits==set(permutations(E))
    return F(8*sum(i*i for i in a.values()),9*20000**6)

K=certificate(support,coeffs)
assert certificate(E,coeffs[:3])==F(155,6)
assert K<F(19024,1000)
print("285 polarization",K)

# Newton-Cotes integration of degree <= 8 with weights verified on monomials.
weights=[989,5888,-928,10496,-4540,10496,-928,5888,989]
assert all(sum(w*F(i,8)**d for i,w in enumerate(weights))==F(28350,d+1)
           for d in range(9))
def integrate(a,b,f):
    return (b-a)*sum(w*f(a+(b-a)*i/8) for i,w in enumerate(weights))/28350

def retained(c):
    L=(1-c)/2
    Z=1-L
    faces=[(67,-236,127),(391,-469,1576),(301,-375,1202),(25,-39,86),(0,0,1)]
    knots=[1/(2-t) for t in [F(67,490),F(1,7),F(1,4),F(347,1219),F(50,121),F(1)]]
    value=0
    for j,(A,B,D) in enumerate(faces):
        # x = a*k+b. Lower bounds, upper bounds, and z switches.
        lines=[(F(A+2*B,D),F(-B,D)),(F(1,2),-F(1,4)),(2,-F(3,2)),
               (0,L),(1,-Z),(F(1,2),0),(4,-2),(2,-1),(-1,1),(0,Z-F(1,2))]
        points={knots[j],knots[j+1],F(3,2)-Z}
        for (a,b),(d,e) in combinations(lines,2):
            if a!=d: points.add(F(e-b,a-d))
        cuts=sorted(k for k in points if knots[j]<=k<=knots[j+1])
        def section(k):
            xs=[a*k+b for a,b in lines]
            left,right=max(xs[:5]),min(xs[5:7]) if j<2 else xs[5]
            if left>=right:return F(0)
            xs=sorted({left,right}|{x for x in xs[7:] if left<x<right})
            def inner(x):
                y=k-x
                bot,top=max(y,1-k),min(x+F(1,2),F(3,2)-k,Z)
                assert top>=bot
                d=y-x
                def primitive(z):
                    v=z-y
                    return d*d*(v**5/5+d*v**4/2+d*d*v**3/3)
                return primitive(top)-primitive(bot)
            return sum(integrate(a,b,inner) for a,b in zip(xs,xs[1:]))
        value+=sum(integrate(a,b,section) for a,b in zip(cuts,cuts[1:]))
    return 42*c**9-fac(9)*value/2

c=F(501,1000)
b=retained(c)
assert b==F(675216118756674932315925695965025599,986911342592000000000000000000000000000)
B=42*(1-c**9)+K*b
print("285 mass and projection ceiling",b,B,-(-B*10**9//1))
d=F(5016,10000)
B2=42*(1-d**9)+K*retained(d)
assert B2<B
print("285 final ceiling and upper billionths",B2,-(-B2*10**9//1))
assert B2<F(41929413666,10**9)
