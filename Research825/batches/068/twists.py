"""ID 392. Integer square kernels, signed twist checks and two-way counts.
The predicates tested here are auxiliary. No Mordell-Weil ranks are inferred.
"""
from math import isqrt

H = 32768
mu = [1]*(H+1)
ker = list(range(H+1))
for p in range(2,H+1):
    if mu[p]!=1 or any(p%i==0 for i in range(2,isqrt(p)+1)):
        continue
    for v in range(p,H+1,p):
        mu[v] *= -1
    for v in range(p*p,H+1,p*p):
        mu[v] = 0
        while ker[v]%(p*p)==0:
            ker[v] //= p*p

# Compare the actual coefficients of y^2=x^3-d^2 x+d^3 over Q,
# also testing a nontrivial point paired with each t in [-30,30].
def rhs(d,x):
    return x**3-d*d*x+d**3

for n in range(1,H+1):
    s = ker[n]
    m = isqrt(n//s)
    assert n==s*m*m and mu[s]!=0 and (mu[n]!=0)==(s==n)
    for sign in (-1,1):
        for x in range(4):
            assert rhs(sign*n,m*m*x)==m**6*rhs(sign*s,x)
for t in range(-30,31):
    f = rhs(1,t)
    s = ker[abs(f)]*(1 if f>0 else -1)
    x,y = s*t,s*s*isqrt(f//s)
    assert rhs(s,x)==y*y
    for m in range(1,21):
        assert rhs(s*m*m,m*m*x)==(m**3*y)**2

card = [1+sum((rhs(d,x)-y*y)%13==0 for x in range(13) for y in range(13))
        for d in range(13)]
q = [0]*(H+1)
for n in range(1,H+1):
    q[n] = q[n-1]+int(ker[n]==n)

a = [(0,0,0,0)]
b = [(0,0,0,0)]
for n in range(1,H+1):
    s = ker[n]
    # Signed counts for total, a finite-field test, and two sharpness examples.
    row = (2,sum(card[d%13]>14 for d in (s,-s)),1+(s==1),
           1+(isqrt(q[s])**2==q[s]))
    a.append(tuple(x+y for x,y in zip(a[-1],row)))
    b.append(tuple(x+y*(s==n) for x,y in zip(b[-1],row)))

for n in range(1,H+1):
    fwd = [0]*4
    rev = [0]*4
    for k in range(1,isqrt(n)+1):
        t = n//(k*k)
        for i in range(4):
            fwd[i] += b[t][i]
            rev[i] += mu[k]*a[t][i]
    assert tuple(fwd)==a[n] and tuple(rev)==b[n]
    assert a[n][0]==2*n and b[n][0]==2*q[n]
    assert a[n][2]-n==isqrt(n) and b[n][2]-q[n]==1
    assert b[n][3]-q[n]==isqrt(q[n])
    if n in (1,16,1024,H):
        print(n,"all",a[n],"squarefree",b[n])
