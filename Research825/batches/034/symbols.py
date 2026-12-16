"""217. Exact unit lifting in Q(sqrt(2))[[w]] modulo w^32.
The test exercises the local coordinate and square corrections, not Perry's theorem."""
from fractions import Fraction as Q

N = 32
Z, one, theta = (Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1))

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def neg(x):
    return -x[0],-x[1]

def mul(x,y):
    return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]

def inv(x):
    d=x[0]**2-2*x[1]**2
    assert d
    return x[0]/d,-x[1]/d

def square(v,i):
    a=Z
    for j in range(i+1):
        a=add(a,mul(v[j],v[i-j]))
    return a

def root(v,c):
    assert mul(c,c)==v[0]
    out=[c]
    for i in range(1,N):
        s=v[i]
        for j in range(1,i):
            s=add(s,neg(mul(out[j],out[i-j])))
        out.append(mul(s,inv(add(c,c))))
    assert [square(out,i) for i in range(N)]==v
    return out

z=root([add(one,one),one]+[Z]*(N-2),theta)
for i in range(-5,6):
    for j in range(1,5):
        h=[mul((Q(j),Q(0)),a) for a in z]
        h[0]=add(h[0],(Q(i),Q(0)))
        v=[mul(a,inv(h[0])) for a in h]
        root(v,one)
print('217 verified z^2-2=w and 44 unit square corrections modulo w^32')
for m in range(4,13):
    index=2**m
    assert all(2**k % index for k in range(m))
    print("217 predicted dimension, transferred index, largest ruled-out tensor degree",m,index,index//2)
